module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.ResidualLocksTight
public import Strategy.Proofs.ZelinskyAndRoberts
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou B résiduel (`5 ≤ α`) — 3-factorisation cyclotomique et obstructions (`R8`, Bloc 1)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`, zéro `native_decide`) :

## Bloc 0 — Auxiliaires privés (`_lbf`)
- Positivité, parité, factorisation carrée, `sigma_prime_pow_mul_split_lbf`, congruences `ZMod q`
  sur `Q ^ 2 ± Q + 1`, divisibilités sans facteur carré `squarefree_factor_dvd_half_lbf`.

## Bloc 1 — 3-factorisation exacte (`α ≡ 5 [MOD 6]` & `α = 5`) et obstructions Sylvester/Roberts
1. `quad_pm_self_add_one_not_square_and_bounds` ;
2. `alpha_mod_six_eq_five_three_factorization` ;
3. `alpha_five_exact_three_factorization` ;
4. `alpha_mod_six_eq_five_sylvester_and_roberts`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_lbf`, 100 % `ℕ`/`ℤ`) -/

private theorem m_pos_lbf {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lbf {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem hp5_lbf {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have h2 := P.hp_prime.two_le
  have h4 := P.hp4
  omega

private theorem odd_of_dvd_odd_lbf {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem factorization_le_one_of_squarefree_lbf {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem eq_of_squarefree_mul_sq_eq_lbf {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hs₂ hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

private theorem squarefree_dvd_mul_of_coprime_sq_lbf {s A B w : ℕ}
    (hs : Squarefree s) (hs_pos : 0 < s) (hw_pos : 0 < w)
    (hcop : Nat.Coprime A B) (hdvd_prod : s * w ^ 2 = A * B) :
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      A = sA * x ^ 2 ∧ B = sB * y ^ 2 ∧
      s = sA * sB ∧ w = x * y := by
  have hAB_pos : 0 < A * B := by
    rw [← hdvd_prod]
    exact Nat.mul_pos hs_pos (pow_pos hw_pos 2)
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun hA0 ↦ by rw [hA0, zero_mul] at hAB_pos; omega
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by rw [hB0, mul_zero] at hAB_pos; omega
  obtain ⟨sA, x, hsA_pos, hx_pos, hx2sA_eq, hsA_sf⟩ := Nat.sq_mul_squarefree_of_pos hA_pos
  obtain ⟨sB, y, hsB_pos, hy_pos, hy2sB_eq, hsB_sf⟩ := Nat.sq_mul_squarefree_of_pos hB_pos
  have hA_eq : A = sA * x ^ 2 := by rw [← hx2sA_eq, mul_comm]
  have hB_eq : B = sB * y ^ 2 := by rw [← hy2sB_eq, mul_comm]
  have hsA_dvd_A : sA ∣ A := ⟨x ^ 2, hA_eq⟩
  have hsB_dvd_B : sB ∣ B := ⟨y ^ 2, hB_eq⟩
  have hx_dvd_A : x ∣ A := ⟨sA * x, by rw [hA_eq]; ring⟩
  have hy_dvd_B : y ∣ B := ⟨sB * y, by rw [hB_eq]; ring⟩
  have hcop_s : Nat.Coprime sA sB := (hcop.coprime_dvd_left hsA_dvd_A).coprime_dvd_right hsB_dvd_B
  have hcop_xy : Nat.Coprime x y := (hcop.coprime_dvd_left hx_dvd_A).coprime_dvd_right hy_dvd_B
  have hsAB_sf : Squarefree (sA * sB) := (Nat.squarefree_mul hcop_s).mpr ⟨hsA_sf, hsB_sf⟩
  have hprod_eq : (sA * sB) * (x * y) ^ 2 = s * w ^ 2 := by
    calc
      (sA * sB) * (x * y) ^ 2 = (sA * x ^ 2) * (sB * y ^ 2) := by ring
      _ = A * B := by rw [← hA_eq, ← hB_eq]
      _ = s * w ^ 2 := hdvd_prod.symm
  have hs_eq : s = sA * sB :=
    (eq_of_squarefree_mul_sq_eq_lbf hsAB_sf hs (Nat.mul_pos hx_pos hy_pos) hw_pos hprod_eq).symm
  have hw_sq : (x * y) ^ 2 = w ^ 2 := by
    rw [← hs_eq] at hprod_eq
    exact Nat.mul_left_cancel hs_pos hprod_eq
  have hw_eq : w = x * y := (Nat.pow_left_injective (by decide : 2 ≠ 0) hw_sq).symm
  exact ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, hcop_s, hcop_xy,
    hA_eq, hB_eq, hs_eq, hw_eq⟩

private theorem sigma_one_prime_pow_factor_half_lbf {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
    rwa [hsub] at h
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
    rwa [hsub] at h
  have hpow : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
  have hsum : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k = p ^ (2 * k) + p ^ k := by
    calc
      1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k
        = (1 + (p - 1) * σ 1 (p ^ (k - 1))) * (p ^ k + 1) := by ring
      _ = p ^ k * (p ^ k + 1) := by rw [h2]
      _ = p ^ k * p ^ k + p ^ k := by ring
      _ = p ^ (2 * k) + p ^ k := by rw [← hpow]
  have hprod : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) = p ^ (2 * k) :=
    Nat.add_right_cancel hsum
  have hmul : (p - 1) * σ 1 (p ^ (2 * k - 1)) =
      (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) :=
    Nat.add_left_cancel (h1.trans hprod.symm)
  exact Nat.mul_left_cancel (by have := hp.two_le; omega) hmul

private theorem sigma_prime_pow_mul_split_lbf {q : ℕ} (hq : q.Prime) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    σ 1 (q ^ (a * b - 1)) =
      (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) := by
  have hsum : ∀ k : ℕ,
      ∑ i ∈ Finset.range (a * k), q ^ i =
        (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range k, (q ^ a) ^ j) := by
    intro k
    induction k with
    | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add, ← pow_mul, mul_comm]
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsub : a * b - 1 + 1 = a * b := Nat.sub_add_cancel hab
  rw [sigma_one_prime_pow hq, hsub]
  exact hsum b

private theorem zmod_quad_add_self_add_one_eq_zero_lbf {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (y : ZMod q) (hy : y ^ 2 + y + 1 = 0) :
    3 ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hy_ne0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    norm_num at hy
  have hy3 : y ^ 3 = 1 := by
    have h : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
    rw [hy, mul_zero] at h
    exact sub_eq_zero.mp h
  have hfermat : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne0
  have h3_ne0 : (3 : ZMod q) ≠ 0 := by
    intro h30
    have hq_dvd_3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq_dvd_3
    exact hq3 this
  have hq3_cases : (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1 ∨ (q - 1) % 3 = 2 := by omega
  rcases hq3_cases with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have hq1_eq : q - 1 = 3 * ((q - 1) / 3) + 1 := by omega
    rw [hq1_eq, pow_add, pow_mul, hy3, one_pow, one_mul, pow_one] at hfermat
    rw [hfermat] at hy
    have h30 : (3 : ZMod q) = 0 := by linear_combination hy
    exact h3_ne0 h30
  · exfalso
    have hq1_eq : q - 1 = 3 * ((q - 1) / 3) + 2 := by omega
    rw [hq1_eq, pow_add, pow_mul, hy3, one_pow, one_mul] at hfermat
    have hy_eq : y = -2 := by linear_combination hy - hfermat
    rw [hy_eq] at hy
    have h30 : (3 : ZMod q) = 0 := by linear_combination hy
    exact h3_ne0 h30

private theorem squarefree_odd_prime_factors_mod_six_eq_one_lbf {s : ℕ}
    (hs_sf : Squarefree s) (hs_odd : Odd s) (hs_ne1 : s ≠ 1) (hndvd3 : ¬ (3 ∣ s))
    (hpf : ∀ q : ℕ, q.Prime → q ∣ s → q = 3 ∨ q % 6 = 1) :
    (7 ≤ s ∧ (s ≠ 7 → 13 ≤ s)) := by
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_sf.ne_zero
  have hs_gt1 : 1 < s := by
    have := Nat.odd_iff.mp hs_odd
    omega
  obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr hs_gt1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ s := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_ne3 : q ≠ 3 := fun hq3 ↦ hndvd3 (hq3 ▸ hq_dvd)
  have hq_mod6 : q % 6 = 1 := (hpf q hq_prime hq_dvd).resolve_left hq_ne3
  have hq_ge7 : 7 ≤ q := by
    have := hq_prime.two_le
    omega
  have hs_ge7 : 7 ≤ s := le_trans hq_ge7 (Nat.le_of_dvd hs_pos hq_dvd)
  refine ⟨hs_ge7, fun hs_ne7 ↦ ?_⟩
  by_cases hq_eq7 : q = 7
  · obtain ⟨t, ht⟩ := hq_dvd
    rw [hq_eq7] at ht
    have ht_ne1 : t ≠ 1 := fun ht1 ↦ by rw [ht1, mul_one] at ht; exact hs_ne7 ht
    have ht_ge2 : 2 ≤ t := by
      have : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by rw [ht0, mul_zero] at ht; exact hs_pos.ne' ht
      omega
    calc
      13 ≤ 7 * 2 := by decide
      _ ≤ 7 * t := Nat.mul_le_mul_left 7 ht_ge2
      _ = s := ht.symm
  · have hq_ge13 : 13 ≤ q := by omega
    exact le_trans hq_ge13 (Nat.le_of_dvd hs_pos hq_dvd)

private theorem squarefree_factor_dvd_half_lbf {F C sF z s w : ℕ}
    (hF_pos : 0 < F) (hC_pos : 0 < C) (hsF_pos : 0 < sF) (hz_pos : 0 < z)
    (hs_pos : 0 < s) (hw_pos : 0 < w)
    (hsF_sf : Squarefree sF) (hs_sf : Squarefree s)
    (hF_fac : F = sF * z ^ 2) (hFC : F * C = s * w ^ 2)
    (hgcd : ∀ q : ℕ, q.Prime → q ∣ F → q ∣ C → q = 3) :
    sF ∣ 3 * s ∧ ((¬ (3 ∣ F) ∨ ¬ (3 ∣ C)) → sF ∣ s) := by
  have hkey : ∀ q : ℕ, q.Prime → q ∣ sF → (q ≠ 3 ∨ ¬ (3 ∣ F) ∨ ¬ (3 ∣ C)) →
      s.factorization q = 1 := by
    intro q hq hq_sF hcond
    have hq_F : q ∣ F := dvd_trans hq_sF ⟨z ^ 2, hF_fac⟩
    have hq_ndvd_C : ¬ (q ∣ C) := fun hq_C ↦ by
      have hq3 : q = 3 := hgcd q hq hq_F hq_C
      rcases hcond with hne3 | hnF | hnC
      · exact hne3 hq3
      · exact hnF (hq3 ▸ hq_F)
      · exact hnC (hq3 ▸ hq_C)
    have hCq : C.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ndvd_C
    have hsFq : sF.factorization q = 1 := by
      have hle : sF.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hsF_sf hq
      have hpos : 0 < sF.factorization q := hq.factorization_pos_of_dvd hsF_pos.ne' hq_sF
      omega
    have hFq : F.factorization q = 1 + 2 * z.factorization q := by
      rw [hF_fac, Nat.factorization_mul hsF_pos.ne' (pow_ne_zero 2 hz_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul, hsFq]
    have heq : (F * C).factorization q = (s * w ^ 2).factorization q := by rw [hFC]
    rw [Nat.factorization_mul hF_pos.ne' hC_pos.ne', add_apply, hCq, add_zero, hFq,
      Nat.factorization_mul hs_pos.ne' (pow_ne_zero 2 hw_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at heq
    have hsq : s.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hs_sf hq
    omega
  constructor
  · have h3s_pos : 0 < 3 * s := Nat.mul_pos (by decide) hs_pos
    rw [← Nat.factorization_le_iff_dvd hsF_pos.ne' h3s_pos.ne']
    intro q
    by_cases hq : q.Prime
    · rw [Nat.factorization_mul (by decide : 3 ≠ 0) hs_pos.ne', add_apply]
      by_cases hq_sF : q ∣ sF
      · have hsFq : sF.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hsF_sf hq
        by_cases hq3 : q = 3
        · subst hq3
          rw [Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
          omega
        · rw [hkey q hq hq_sF (Or.inl hq3)]
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hq_sF]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime sF hq]
      exact Nat.zero_le _
  · intro hdisj
    rw [← Nat.factorization_le_iff_dvd hsF_pos.ne' hs_pos.ne']
    intro q
    by_cases hq : q.Prime
    · by_cases hq_sF : q ∣ sF
      · have hsFq : sF.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hsF_sf hq
        rw [hkey q hq hq_sF (Or.inr hdisj)]
        exact hsFq
      · rw [Nat.factorization_eq_zero_of_not_dvd hq_sF]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime sF hq]
      exact Nat.zero_le _

private theorem three_dvd_of_mod_nine_eq_three_sq_mul_lbf {N s z : ℕ}
    (hN : N = s * z ^ 2) (hmod9 : N % 9 = 3) : 3 ∣ s := by
  have h3N : 3 ∣ N := Nat.dvd_of_mod_eq_zero (by omega)
  have hnot9N : ¬ (9 ∣ N) := fun h9 ↦ by omega
  rw [hN] at h3N hnot9N
  rcases Nat.prime_three.dvd_mul.mp h3N with h3s | h3z2
  · exact h3s
  · exfalso
    have h3z : 3 ∣ z := Nat.prime_three.dvd_of_dvd_pow h3z2
    have h9z2 : 9 ∣ z ^ 2 := by simpa only [sq] using Nat.mul_dvd_mul h3z h3z
    exact hnot9N (dvd_mul_of_dvd_right h9z2 s)

private theorem pow_odd_mod_three_lbf {p r : ℕ} (hp_ndvd3 : ¬ (3 ∣ p)) (hr : Odd r) :
    p ^ r % 3 = p % 3 := by
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [sq, Nat.mul_mod]
    rcases hp3 with h | h <;> rw [h]
  rcases hr with ⟨t, rfl⟩
  induction t with
  | zero => simp only [mul_zero, zero_add, pow_one]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hp2_mod3,
      mul_one, Nat.mod_mod]

private theorem add_one_dvd_pow_add_one_of_odd_lbf {Q r : ℕ} (hr : Odd r) :
    Q + 1 ∣ Q ^ r + 1 := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    exact one_dvd _
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hsq : (Q + 1) * (Q - 1) + 1 = Q ^ 2 := by
      have h1 : (Q + 1) * (Q - 1) + (Q + 1) = Q ^ 2 + Q := by
        calc
          (Q + 1) * (Q - 1) + (Q + 1) = (Q + 1) * (Q - 1 + 1) := by ring
          _ = (Q + 1) * Q := by rw [Nat.sub_add_cancel hQ1]
          _ = Q ^ 2 + Q := by ring
      omega
    rcases hr with ⟨t, rfl⟩
    induction t with
    | zero => rw [mul_zero, zero_add, pow_one]
    | succ t ih =>
      have hexp : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      have hdecomp :
          Q ^ (2 * (t + 1) + 1) + 1 =
            (Q + 1) * ((Q - 1) * Q ^ (2 * t + 1)) + (Q ^ (2 * t + 1) + 1) := by
        calc
          Q ^ (2 * (t + 1) + 1) + 1 = Q ^ 2 * Q ^ (2 * t + 1) + 1 := by rw [hexp, pow_add]
          _ = ((Q + 1) * (Q - 1) + 1) * Q ^ (2 * t + 1) + 1 := by rw [← hsq]
          _ = (Q + 1) * ((Q - 1) * Q ^ (2 * t + 1)) + (Q ^ (2 * t + 1) + 1) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_right _ _) ih

private theorem sum_pow_mod_three_eq_one_lbf {p k : ℕ} (hp3 : p % 3 = 2) (hk : Odd k) :
    (∑ i ∈ Finset.range k, p ^ i) % 3 = 1 := by
  have hp2 : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp3]
  rcases hk with ⟨t, rfl⟩
  induction t with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
    decide
  | succ t ih =>
    have hadd :
        ∑ i ∈ Finset.range (2 * (t + 1) + 1), p ^ i =
          (∑ i ∈ Finset.range (2 * t + 1), p ^ i) + p ^ (2 * t + 1) + p ^ (2 * t + 2) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
    have hih : (∑ i ∈ Finset.range (2 * t + 1), p ^ i) % 3 = 1 := ih
    have hndvd3 : ¬ (3 ∣ p) := fun h3 ↦ by
      have h0 : p % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      rw [hp3] at h0
      exact absurd h0 (by decide)
    have h2t1 : p ^ (2 * t + 1) % 3 = 2 :=
      (pow_odd_mod_three_lbf hndvd3 ⟨t, rfl⟩).trans hp3
    have h2t2 : p ^ (2 * t + 2) % 3 = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul, Nat.pow_mod, hp2, one_pow]
      decide
    rw [hadd, Nat.add_mod, Nat.add_mod (∑ i ∈ Finset.range (2 * t + 1), p ^ i), hih, h2t1, h2t2]

/-! ### Bloc 1 — 3-factorisation exacte (`α ≡ 5 [MOD 6]` & `α = 5`) et obstructions Sylvester/Roberts -/

/-- **[Bloc 1 — Théorème 1 (100 % `ℕ`)]** Non-carré inconditionnel de `Q ^ 2 - Q + 1` et
`Q ^ 2 + Q + 1` pour tout `2 ≤ Q` avec `Q % 4 = 1`, coprimalité, parité/congruences mod 4 et mod 9,
dichotomie des diviseurs premiers (`q = 3 ∨ q % 6 = 1`), et bornes exactes sur leurs parties sans
facteur carré `(s₁, s₂)` (`13 ≤ s₁`, `3 ≤ s₂`, `39 ≤ s₁ * s₂`, `2 ≤ omega (s₁ * s₂)`). -/
theorem quad_pm_self_add_one_not_square_and_bounds (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ4 : Q % 4 = 1) :
    (∀ z : ℕ, Q ^ 2 - Q + 1 ≠ z ^ 2 ∧ Q ^ 2 + Q + 1 ≠ z ^ 2) ∧
    Nat.Coprime (Q ^ 2 - Q + 1) (Q ^ 2 + Q + 1) ∧
    Odd (Q ^ 2 - Q + 1) ∧ Odd (Q ^ 2 + Q + 1) ∧
    (Q ^ 2 - Q + 1) % 4 = 1 ∧ (Q ^ 2 + Q + 1) % 4 = 3 ∧
    (∀ q : ℕ, q.Prime → (q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) → q = 3 ∨ q % 6 = 1) ∧
    (Q % 3 = 1 → ¬ (3 ∣ Q ^ 2 - Q + 1) ∧ (Q ^ 2 + Q + 1) % 9 = 3) ∧
    (Q % 3 = 2 → ¬ (3 ∣ Q ^ 2 + Q + 1) ∧ (Q ^ 2 - Q + 1) % 9 = 3) ∧
    ∃ s₁ s₂ z₁ z₂ : ℕ,
      0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
      Squarefree s₁ ∧ Squarefree s₂ ∧ Odd s₁ ∧ Odd s₂ ∧ Nat.Coprime s₁ s₂ ∧
      Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 ∧ Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 ∧
      s₁ % 4 = 1 ∧ s₂ % 4 = 3 ∧
      13 ≤ s₁ ∧ 3 ≤ s₂ ∧ 39 ≤ s₁ * s₂ ∧ 21 ≤ s₁ * s₂ ∧ 2 ≤ omega (s₁ * s₂) ∧
      (Q % 3 = 1 → 3 ∣ s₂ ∧ ¬ (3 ∣ s₁)) ∧
      (Q % 3 = 2 → 3 ∣ s₁ ∧ ¬ (3 ∣ s₂) ∧ 7 ≤ s₂ ∧ 21 ≤ s₁ ∧ 2 ≤ omega s₁) := by
  have hQ_le_sq : Q ≤ Q ^ 2 := by
    calc
      Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
      _ = Q ^ 2 := (sq Q).symm
  have hnot_sq : ∀ z : ℕ, Q ^ 2 - Q + 1 ≠ z ^ 2 ∧ Q ^ 2 + Q + 1 ≠ z ^ 2 := by
    intro z
    constructor
    · intro h
      have h1 : (Q - 1) ^ 2 < z ^ 2 := by
        rw [← h]
        zify [hQ_le_sq, (by omega : 1 ≤ Q)]
        nlinarith
      have h2 : z ^ 2 < Q ^ 2 := by
        rw [← h]
        omega
      have hlt1 : Q - 1 < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have hlt2 : z < Q := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h2
      omega
    · intro h
      have h1 : Q ^ 2 < z ^ 2 := by
        rw [← h]
        omega
      have h2 : z ^ 2 < (Q + 1) ^ 2 := by
        rw [← h]
        nlinarith
      have hlt1 : Q < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have hlt2 : z < Q + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h2
      omega
  obtain ⟨t4, ht4⟩ : ∃ t4 : ℕ, Q = 4 * t4 + 1 := ⟨Q / 4, by omega⟩
  have hF1_mod4 : (Q ^ 2 - Q + 1) % 4 = 1 := by
    have hid : Q ^ 2 - Q + 1 = 1 + 4 * (4 * t4 ^ 2 + t4) := by
      zify [hQ_le_sq]
      rw [ht4]
      push_cast
      ring
    rw [hid, Nat.add_mul_mod_self_left]
  have hF2_mod4 : (Q ^ 2 + Q + 1) % 4 = 3 := by
    have hid : Q ^ 2 + Q + 1 = 3 + 4 * (4 * t4 ^ 2 + 3 * t4) := by
      rw [ht4]
      ring
    rw [hid, Nat.add_mul_mod_self_left]
  have hF1_odd : Odd (Q ^ 2 - Q + 1) := Nat.odd_iff.mpr (by omega)
  have hF2_odd : Odd (Q ^ 2 + Q + 1) := Nat.odd_iff.mpr (by omega)
  have hcop_F12 : Nat.Coprime (Q ^ 2 - Q + 1) (Q ^ 2 + Q + 1) := by
    refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
    have hq_odd : q ≠ 2 := fun hq2' ↦ by
      rw [hq2'] at hq2
      exact (Nat.not_even_iff_odd.mpr hF2_odd) (even_iff_two_dvd.mpr hq2)
    have hdiff : Q ^ 2 + Q + 1 - (Q ^ 2 - Q + 1) = 2 * Q := by omega
    have hq_2Q : q ∣ 2 * Q := by
      rw [← hdiff]
      exact Nat.dvd_sub hq2 hq1
    have hcop_q2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun h2 ↦
      hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    have hq_Q : q ∣ Q := hcop_q2.dvd_of_dvd_mul_left hq_2Q
    have hq_Q2Q : q ∣ Q ^ 2 + Q := dvd_add (dvd_pow hq_Q (by decide)) hq_Q
    have hq_1 : q ∣ 1 := (Nat.dvd_add_right hq_Q2Q).mp hq2
    exact hq.not_dvd_one hq_1
  have hpf_mod6 : ∀ q : ℕ, q.Prime → (q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) → q = 3 ∨ q % 6 = 1 := by
    intro q hq hqdvd
    by_cases hq3 : q = 3
    · exact Or.inl hq3
    · right
      have : Fact q.Prime := ⟨hq⟩
      have hq_ne2 : q ≠ 2 := fun hq2 ↦ by
        rw [hq2] at hqdvd
        rcases hqdvd with h1 | h2
        · exact (Nat.not_even_iff_odd.mpr hF1_odd) (even_iff_two_dvd.mpr h1)
        · exact (Nat.not_even_iff_odd.mpr hF2_odd) (even_iff_two_dvd.mpr h2)
      have h3_dvd : 3 ∣ q - 1 := by
        rcases hqdvd with h1 | h2
        · have hz : ((Q ^ 2 - Q + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr h1
          have hcast : ((Q ^ 2 - Q + 1 : ℕ) : ZMod q) = (Q : ZMod q) ^ 2 - (Q : ZMod q) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hQ_le_sq, Nat.cast_pow, Nat.cast_one]
          rw [hcast] at hz
          have hy : (-(Q : ZMod q)) ^ 2 + (-(Q : ZMod q)) + 1 = 0 := by linear_combination hz
          exact zmod_quad_add_self_add_one_eq_zero_lbf hq hq3 (-(Q : ZMod q)) hy
        · have hz : ((Q ^ 2 + Q + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr h2
          push_cast at hz
          exact zmod_quad_add_self_add_one_eq_zero_lbf hq hq3 (Q : ZMod q) hz
      have hq_odd_mod : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      rcases h3_dvd with ⟨t, ht⟩
      omega
  have hmod3_1 : Q % 3 = 1 → ¬ (3 ∣ Q ^ 2 - Q + 1) ∧ (Q ^ 2 + Q + 1) % 9 = 3 := by
    intro hQ3
    obtain ⟨t3, ht3⟩ : ∃ t3 : ℕ, Q = 3 * t3 + 1 := ⟨Q / 3, by omega⟩
    have h1 : Q ^ 2 - Q + 1 = 1 + 3 * (3 * t3 ^ 2 + t3) := by
      zify [hQ_le_sq]
      rw [ht3]
      push_cast
      ring
    have h2 : Q ^ 2 + Q + 1 = 3 + 9 * (t3 ^ 2 + t3) := by
      rw [ht3]
      ring
    exact ⟨fun h3 ↦ by omega, by rw [h2, Nat.add_mul_mod_self_left]⟩
  have hmod3_2 : Q % 3 = 2 → ¬ (3 ∣ Q ^ 2 + Q + 1) ∧ (Q ^ 2 - Q + 1) % 9 = 3 := by
    intro hQ3
    obtain ⟨t3, ht3⟩ : ∃ t3 : ℕ, Q = 3 * t3 + 2 := ⟨Q / 3, by omega⟩
    have h1 : Q ^ 2 + Q + 1 = 1 + 3 * (3 * t3 ^ 2 + 5 * t3 + 2) := by
      rw [ht3]
      ring
    have h2 : Q ^ 2 - Q + 1 = 3 + 9 * (t3 ^ 2 + t3) := by
      zify [hQ_le_sq]
      rw [ht3]
      push_cast
      ring
    exact ⟨fun h3 ↦ by omega, by rw [h2, Nat.add_mul_mod_self_left]⟩
  refine ⟨hnot_sq, hcop_F12, hF1_odd, hF2_odd, hF1_mod4, hF2_mod4, hpf_mod6, hmod3_1, hmod3_2, ?_⟩
  have hF1_pos : 0 < Q ^ 2 - Q + 1 := by omega
  have hF2_pos : 0 < Q ^ 2 + Q + 1 := by omega
  obtain ⟨s₁, z₁, hs₁_pos, hz₁_pos, hz₁_eq, hs₁_sf⟩ := Nat.sq_mul_squarefree_of_pos hF1_pos
  obtain ⟨s₂, z₂, hs₂_pos, hz₂_pos, hz₂_eq, hs₂_sf⟩ := Nat.sq_mul_squarefree_of_pos hF2_pos
  have hF1_eq : Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 := by rw [← hz₁_eq, mul_comm]
  have hF2_eq : Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 := by rw [← hz₂_eq, mul_comm]
  have hs₁_odd : Odd s₁ := odd_of_dvd_odd_lbf hF1_odd ⟨z₁ ^ 2, hF1_eq⟩
  have hs₂_odd : Odd s₂ := odd_of_dvd_odd_lbf hF2_odd ⟨z₂ ^ 2, hF2_eq⟩
  have hz₁_odd : Odd z₁ := odd_of_dvd_odd_lbf hF1_odd ⟨s₁ * z₁, by rw [hF1_eq]; ring⟩
  have hz₂_odd : Odd z₂ := odd_of_dvd_odd_lbf hF2_odd ⟨s₂ * z₂, by rw [hF2_eq]; ring⟩
  have hs₁_ne1 : s₁ ≠ 1 := fun hs1 ↦ by
    have hsq : Q ^ 2 - Q + 1 = z₁ ^ 2 := by rw [hF1_eq, hs1, one_mul]
    exact (hnot_sq z₁).1 hsq
  have hs₂_ne1 : s₂ ≠ 1 := fun hs2 ↦ by
    have hsq : Q ^ 2 + Q + 1 = z₂ ^ 2 := by rw [hF2_eq, hs2, one_mul]
    exact (hnot_sq z₂).2 hsq
  have hz₁_sq_mod4 : z₁ ^ 2 % 4 = 1 := by
    have hz1 := Nat.odd_iff.mp hz₁_odd
    have hcases : z₁ % 4 = 1 ∨ z₁ % 4 = 3 := by omega
    rw [sq, Nat.mul_mod]
    rcases hcases with h | h <;> rw [h]
  have hz₂_sq_mod4 : z₂ ^ 2 % 4 = 1 := by
    have hz2 := Nat.odd_iff.mp hz₂_odd
    have hcases : z₂ % 4 = 1 ∨ z₂ % 4 = 3 := by omega
    rw [sq, Nat.mul_mod]
    rcases hcases with h | h <;> rw [h]
  have hs₁_mod4 : s₁ % 4 = 1 := by
    have hm : (s₁ * z₁ ^ 2) % 4 = 1 := by rwa [← hF1_eq]
    rw [Nat.mul_mod, hz₁_sq_mod4, mul_one, Nat.mod_mod] at hm
    exact hm
  have hs₂_mod4 : s₂ % 4 = 3 := by
    have hm : (s₂ * z₂ ^ 2) % 4 = 3 := by rwa [← hF2_eq]
    rw [Nat.mul_mod, hz₂_sq_mod4, mul_one, Nat.mod_mod] at hm
    exact hm
  have hcop_s12 : Nat.Coprime s₁ s₂ :=
    (hcop_F12.coprime_dvd_left ⟨z₁ ^ 2, hF1_eq⟩).coprime_dvd_right ⟨z₂ ^ 2, hF2_eq⟩
  have hs₁_pf : ∀ q : ℕ, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1 := fun q hq hqs ↦
    hpf_mod6 q hq (Or.inl (dvd_trans hqs ⟨z₁ ^ 2, hF1_eq⟩))
  have hs₂_pf : ∀ q : ℕ, q.Prime → q ∣ s₂ → q = 3 ∨ q % 6 = 1 := fun q hq hqs ↦
    hpf_mod6 q hq (Or.inr (dvd_trans hqs ⟨z₂ ^ 2, hF2_eq⟩))
  have hs₁_ge13 : 13 ≤ s₁ := by
    obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr (by have := Nat.odd_iff.mp hs₁_odd; omega : 1 < s₁)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ s₁ := Nat.dvd_of_mem_primeFactors hq_mem
    rcases hs₁_pf q hq_prime hq_dvd with rfl | hq_mod6
    · have hs₁_ne3 : s₁ ≠ 3 := by omega
      obtain ⟨u, hu⟩ := hq_dvd
      have hu_odd : Odd u := odd_of_dvd_odd_lbf hs₁_odd ⟨3, by rw [hu, mul_comm]⟩
      have hu_ne1 : u ≠ 1 := fun hu1 ↦ by rw [hu1, mul_one] at hu; exact hs₁_ne3 hu
      have hu_ge3 : 3 ≤ u := by
        have := Nat.odd_iff.mp hu_odd
        omega
      have hu_ne3 : u ≠ 3 := fun hu3 ↦ by
        rw [hu, hu3] at hs₁_sf
        exact Nat.prime_three.not_isUnit (hs₁_sf 3 ⟨1, by ring⟩)
      have hu_ge5 : 5 ≤ u := by
        have := Nat.odd_iff.mp hu_odd
        omega
      calc
        13 ≤ 3 * 5 := by decide
        _ ≤ 3 * u := Nat.mul_le_mul_left 3 hu_ge5
        _ = s₁ := hu.symm
    · by_cases hq7 : q = 7
      · have hs₁_ne7 : s₁ ≠ 7 := by omega
        obtain ⟨u, hu⟩ := hq_dvd
        rw [hq7] at hu
        have hu_odd : Odd u := odd_of_dvd_odd_lbf hs₁_odd ⟨7, by rw [hu, mul_comm]⟩
        have hu_ne1 : u ≠ 1 := fun hu1 ↦ by rw [hu1, mul_one] at hu; exact hs₁_ne7 hu
        have hu_ge3 : 3 ≤ u := by
          have := Nat.odd_iff.mp hu_odd
          omega
        calc
          13 ≤ 7 * 3 := by decide
          _ ≤ 7 * u := Nat.mul_le_mul_left 7 hu_ge3
          _ = s₁ := hu.symm
      · have hq13 : 13 ≤ q := by
          have := hq_prime.two_le
          omega
        exact le_trans hq13 (Nat.le_of_dvd hs₁_pos hq_dvd)
  have hs₂_ge3 : 3 ≤ s₂ := by omega
  have h39 : 39 ≤ s₁ * s₂ := by
    calc
      39 = 13 * 3 := by decide
      _ ≤ s₁ * s₂ := Nat.mul_le_mul hs₁_ge13 hs₂_ge3
  have h21 : 21 ≤ s₁ * s₂ := by omega
  have hω12 : 2 ≤ omega (s₁ * s₂) := by
    have hω1 : 1 ≤ omega s₁ := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hω2 : 1 ≤ omega s₂ := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hdisj : Disjoint s₁.primeFactors s₂.primeFactors := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      have hqp := Nat.prime_of_mem_primeFactors hq1
      have hqg : q ∣ Nat.gcd s₁ s₂ :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) (Nat.dvd_of_mem_primeFactors hq2)
      rw [hcop_s12.gcd_eq_one] at hqg
      exact hqp.not_dvd_one hqg
    have hcard : (s₁ * s₂).primeFactors.card = s₁.primeFactors.card + s₂.primeFactors.card := by
      rw [Nat.primeFactors_mul hs₁_pos.ne' hs₂_pos.ne', Finset.card_union_of_disjoint hdisj]
    have hω1' : 1 ≤ s₁.primeFactors.card := hω1
    have hω2' : 1 ≤ s₂.primeFactors.card := hω2
    unfold omega
    omega
  have hs_mod3_1 : Q % 3 = 1 → 3 ∣ s₂ ∧ ¬ (3 ∣ s₁) := by
    intro hQ3
    obtain ⟨hndvd3, hmod9⟩ := hmod3_1 hQ3
    refine ⟨three_dvd_of_mod_nine_eq_three_sq_mul_lbf hF2_eq hmod9, fun h3s1 ↦ ?_⟩
    exact hndvd3 (dvd_trans h3s1 ⟨z₁ ^ 2, hF1_eq⟩)
  have hs_mod3_2 : Q % 3 = 2 → 3 ∣ s₁ ∧ ¬ (3 ∣ s₂) ∧ 7 ≤ s₂ ∧ 21 ≤ s₁ ∧ 2 ≤ omega s₁ := by
    intro hQ3
    obtain ⟨hndvd3, hmod9⟩ := hmod3_2 hQ3
    have h3s1 : 3 ∣ s₁ := three_dvd_of_mod_nine_eq_three_sq_mul_lbf hF1_eq hmod9
    have hns2 : ¬ (3 ∣ s₂) := fun h3s2 ↦ hndvd3 (dvd_trans h3s2 ⟨z₂ ^ 2, hF2_eq⟩)
    have hs₂_ge7 : 7 ≤ s₂ :=
      (squarefree_odd_prime_factors_mod_six_eq_one_lbf hs₂_sf hs₂_odd hs₂_ne1 hns2 hs₂_pf).1
    obtain ⟨t, ht⟩ := h3s1
    have ht_odd : Odd t := odd_of_dvd_odd_lbf hs₁_odd ⟨3, by rw [ht, mul_comm]⟩
    have ht_sf : Squarefree t := hs₁_sf.squarefree_of_dvd ⟨3, by rw [ht, mul_comm]⟩
    have ht_ne1 : t ≠ 1 := fun ht1 ↦ by rw [ht1, mul_one] at ht; omega
    have hnt3 : ¬ (3 ∣ t) := fun h3t ↦ by
      rw [ht] at hs₁_sf
      obtain ⟨u, rfl⟩ := h3t
      exact Nat.prime_three.not_isUnit (hs₁_sf 3 ⟨u, by ring⟩)
    have ht_pf : ∀ q : ℕ, q.Prime → q ∣ t → q = 3 ∨ q % 6 = 1 := fun q hq hqt ↦
      hs₁_pf q hq (dvd_trans hqt ⟨3, by rw [ht, mul_comm]⟩)
    have ht_ge7 : 7 ≤ t :=
      (squarefree_odd_prime_factors_mod_six_eq_one_lbf ht_sf ht_odd ht_ne1 hnt3 ht_pf).1
    have hs₁_ge21 : 21 ≤ s₁ := by
      calc
        21 = 3 * 7 := by decide
        _ ≤ 3 * t := Nat.mul_le_mul_left 3 ht_ge7
        _ = s₁ := ht.symm
    have hω_s1 : 2 ≤ omega s₁ := by
      have ht_gt1 : 1 < t := by omega
      have hω_t : 1 ≤ omega t := by
        unfold omega
        exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ht_gt1)
      have hdisj : Disjoint (3 : ℕ).primeFactors t.primeFactors := by
        refine Finset.disjoint_left.mpr fun q hq3 hqt ↦ ?_
        have hq_eq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq3)
          Nat.prime_three).mp (Nat.dvd_of_mem_primeFactors hq3)
        rw [hq_eq3] at hqt
        exact hnt3 (Nat.dvd_of_mem_primeFactors hqt)
      have hω_3 : omega 3 = 1 := by
        unfold omega
        rw [Nat.prime_three.primeFactors, Finset.card_singleton]
      unfold omega at hω_t hω_3 ⊢
      have hcard : (3 * t).primeFactors.card = (3 : ℕ).primeFactors.card + t.primeFactors.card := by
        rw [Nat.primeFactors_mul (by decide : 3 ≠ 0) (by omega), Finset.card_union_of_disjoint hdisj]
      have hω_t' : 1 ≤ t.primeFactors.card := hω_t
      have hω_3' : (3 : ℕ).primeFactors.card = 1 := hω_3
      rw [ht, hcard]
      omega
    exact ⟨⟨t, ht⟩, hns2, hs₂_ge7, hs₁_ge21, hω_s1⟩
  exact ⟨s₁, s₂, z₁, z₂, hs₁_pos, hs₂_pos, hz₁_pos, hz₂_pos, hs₁_sf, hs₂_sf, hs₁_odd, hs₂_odd,
    hcop_s12, hF1_eq, hF2_eq, hs₁_mod4, hs₂_mod4, hs₁_ge13, hs₂_ge3, h39, h21, hω12,
    hs_mod3_1, hs_mod3_2⟩

/-- **[Bloc 1 — Théorème 2 (100 % `ℕ`)]** 3-factorisation cyclotomique généralisée pour tout
`5 ≤ P.α` avec `3 ∣ (P.α + 1) / 2` (`α ≡ 5 [MOD 6]`), coprimalités exactes entre les trois
facteurs et `σ 1 (P.p ^ (r - 1))`, lien exact avec `(sA, sB, P.s, P.index)` et dichotomie mod 3
(`39 ≤ P.s`, `2 ≤ omega P.s`, `s₁ * s₂ ∣ 3 * P.s`, `P.p % 3 = 2 → 91 ≤ P.s`). -/
theorem alpha_mod_six_eq_five_three_factorization
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let k := (P.α + 1) / 2
    let r := k / 3
    let Q := P.p ^ r
    Odd r ∧ 1 ≤ r ∧ 3 * r = k ∧ P.α = 6 * r - 1 ∧ Q % 4 = 1 ∧ Q % 3 = P.p % 3 ∧
    σ 1 (P.p ^ (k - 1)) = σ 1 (P.p ^ (r - 1)) * (Q ^ 2 + Q + 1) ∧
    P.p ^ k + 1 = (Q + 1) * (Q ^ 2 - Q + 1) ∧
    2 * P.s * P.v ^ 2 = σ 1 (P.p ^ (r - 1)) * (Q + 1) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) ∧
    Nat.Coprime (σ 1 (P.p ^ (r - 1))) ((Q + 1) / 2) ∧
    Nat.Coprime (σ 1 (P.p ^ (r - 1))) (Q ^ 2 - Q + 1) ∧
    Nat.Coprime ((Q + 1) / 2) (Q ^ 2 + Q + 1) ∧
    Nat.Coprime (Q ^ 2 - Q + 1) (Q ^ 2 + Q + 1) ∧
    Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = (if P.p % 3 = 2 then 3 else 1) ∧
    ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
      0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
      Nat.Coprime s₁ s₂ ∧ Nat.Coprime sA sB ∧
      (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧ Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 ∧ Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      s₁ * s₂ ∣ 3 * P.s ∧ s₁ * s₂ ∣ 3 * radical P.index ∧
      13 ≤ s₁ ∧ 3 ≤ s₂ ∧ 39 ≤ s₁ * s₂ ∧ 2 ≤ omega (s₁ * s₂) ∧
      3 ≤ sA ∧ 7 ≤ sB ∧ 1 ≤ omega sB ∧ sB ≠ 1 ∧
      39 ≤ P.s ∧ 21 ≤ P.s ∧ 7 ≤ P.s ∧ 2 ≤ omega P.s ∧ 39 ≤ P.index ∧ 2 ≤ omega P.index ∧
      (P.p % 3 = 1 → s₁ ∣ sB ∧ 13 ≤ sB ∧
        (¬ (3 ∣ r) → s₂ ∣ sA ∧ s₁ * s₂ ∣ P.s) ∧
        (r = 1 → sA = s₂ ∧ x = z₂ ∧ P.s = s₀ * s₁ * s₂ ∧ P.v = y₀ * z₁ * z₂ ∧ s₁ * s₂ ∣ P.s)) ∧
      (P.p % 3 = 2 → 3 ∣ s₁ ∧ 7 ≤ s₂ ∧ s₂ ∣ sA ∧ 7 ≤ sA ∧ ¬ (3 ∣ sA) ∧ 91 ≤ P.s) := by
  intro k r Q
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hp_ndvd3 : ¬ (3 ∣ P.p) := fun h3p ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
    omega
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have h3r : 3 * r = k := Nat.mul_div_cancel' hk3
  have hr_odd : Odd r := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hk_odd; omega)
  have hr1 : 1 ≤ r := by omega
  have hα_eq : P.α = 6 * r - 1 := by omega
  have hQ4 : Q % 4 = 1 := by
    dsimp only [Q]
    rw [Nat.pow_mod, P.hp4, one_pow]
    decide
  have hQ3 : Q % 3 = P.p % 3 := pow_odd_mod_three_lbf hp_ndvd3 hr_odd
  have hQ5 : 5 ≤ Q := by
    calc
      5 ≤ P.p := hp5
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr1
  have hQ2 : 2 ≤ Q := by omega
  have hQ_le_sq : Q ≤ Q ^ 2 := by
    calc
      Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
      _ = Q ^ 2 := (sq Q).symm
  have hA_split : σ 1 (P.p ^ (k - 1)) = σ 1 (P.p ^ (r - 1)) * (Q ^ 2 + Q + 1) := by
    have hk_sub : r * 3 - 1 = k - 1 := by omega
    rw [← hk_sub, sigma_prime_pow_mul_split_lbf P.hp_prime hr1 (by decide : 1 ≤ 3)]
    have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr1
    have hsum1 : ∑ i ∈ Finset.range r, P.p ^ i = σ 1 (P.p ^ (r - 1)) := by
      rw [sigma_one_prime_pow P.hp_prime, hr_sub]
    have hsum2 : ∑ j ∈ Finset.range 3, (P.p ^ r) ^ j = Q ^ 2 + Q + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      dsimp only [Q]
      ring
    rw [hsum1, hsum2]
  have hB_split : P.p ^ k + 1 = (Q + 1) * (Q ^ 2 - Q + 1) := by
    have hpk : P.p ^ k = Q ^ 3 := by
      dsimp only [Q]
      rw [← h3r, mul_comm 3 r, pow_mul]
    rw [hpk]
    zify [hQ_le_sq]
    ring
  have hσ_eq : 2 * P.s * P.v ^ 2 =
      σ 1 (P.p ^ (r - 1)) * (Q + 1) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
    have hα_2k : P.α = 2 * k - 1 := by omega
    calc
      2 * P.s * P.v ^ 2 = σ 1 (P.p ^ P.α) := P.hsigma_p.symm
      _ = σ 1 (P.p ^ (2 * k - 1)) := by rw [hα_2k]
      _ = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) :=
          sigma_one_prime_pow_factor_half_lbf P.hp_prime (by omega)
      _ = (σ 1 (P.p ^ (r - 1)) * (Q ^ 2 + Q + 1)) * ((Q + 1) * (Q ^ 2 - Q + 1)) := by
          rw [hA_split, hB_split]
      _ = σ 1 (P.p ^ (r - 1)) * (Q + 1) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by ring
  obtain ⟨_, hk3_ge, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
      hsA_odd, hsB_odd, hcop_sAB, _, hs_eq, hv_eq, hA_fac, hB_fac, hsA_ge3, _, _, _, _, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  change 3 ≤ k at hk3_ge
  set A₀ : ℕ := σ 1 (P.p ^ (r - 1))
  set F₀ : ℕ := (Q + 1) / 2
  set F₁ : ℕ := Q ^ 2 - Q + 1
  set F₂ : ℕ := Q ^ 2 + Q + 1
  have h2F₀ : 2 * F₀ = Q + 1 := by omega
  have hpk_odd : Odd (P.p ^ k) := (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow
  have hpk_mod2 : P.p ^ k % 2 = 1 := Nat.odd_iff.mp hpk_odd
  have hA_odd : Odd (σ 1 (P.p ^ (k - 1))) := by
    have hkm1_not_odd : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hk_odd
      omega
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hnot_even : ¬ Even (σ 1 (P.p ^ (k - 1))) := by
      rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd (k - 1)]
      exact hkm1_not_odd
    exact Nat.not_even_iff_odd.mp hnot_even
  have hcop_AB : Nat.Coprime (σ 1 (P.p ^ (k - 1))) ((P.p ^ k + 1) / 2) := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [show P.p ^ k + 1 = 2 * ((P.p ^ k + 1) / 2) by omega]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rwa [hsub] at h
    have hq_lhs : q ∣ (P.p - 1) * σ 1 (P.p ^ (k - 1)) := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * σ 1 (P.p ^ (k - 1)) + 2 = P.p ^ k + 1 := by
        have hpos : 1 ≤ P.p ^ k := pow_pos P.hp_prime.pos k
        omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  have hB_eq_F01 : (P.p ^ k + 1) / 2 = F₀ * F₁ := by
    have h : 2 * ((P.p ^ k + 1) / 2) = 2 * (F₀ * F₁) := by
      calc
        2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by omega
        _ = (Q + 1) * F₁ := hB_split
        _ = (2 * F₀) * F₁ := by rw [h2F₀]
        _ = 2 * (F₀ * F₁) := by ring
    omega
  have hA₀_dvd_A : A₀ ∣ σ 1 (P.p ^ (k - 1)) := ⟨F₂, hA_split⟩
  have hF₂_dvd_A : F₂ ∣ σ 1 (P.p ^ (k - 1)) := ⟨A₀, by rw [hA_split, mul_comm]⟩
  have hF₀_dvd_B : F₀ ∣ (P.p ^ k + 1) / 2 := ⟨F₁, hB_eq_F01⟩
  have hF₁_dvd_B : F₁ ∣ (P.p ^ k + 1) / 2 := ⟨F₀, by rw [hB_eq_F01, mul_comm]⟩
  have hcop_A0_F0 : Nat.Coprime A₀ F₀ :=
    (hcop_AB.coprime_dvd_left hA₀_dvd_A).coprime_dvd_right hF₀_dvd_B
  have hcop_A0_F1 : Nat.Coprime A₀ F₁ :=
    (hcop_AB.coprime_dvd_left hA₀_dvd_A).coprime_dvd_right hF₁_dvd_B
  have hcop_F0_F2 : Nat.Coprime F₀ F₂ :=
    ((hcop_AB.coprime_dvd_left hF₂_dvd_A).coprime_dvd_right hF₀_dvd_B).symm
  obtain ⟨_, hcop_F12, hF1_odd, hF2_odd, _, _, _, _, _, s₁, s₂, z₁, z₂,
      hs₁_pos, hs₂_pos, hz₁_pos, hz₂_pos, hs₁_sf, hs₂_sf, hs₁_odd, hs₂_odd, hcop_s12,
      hF1_fac, hF2_fac, hs₁_mod4, hs₂_mod4, hs₁_ge13, hs₂_ge3, h39_s12, _, hω_s12,
      hs12_mod3_1, hs12_mod3_2⟩ :=
    quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4
  have hgcd_F01 : Nat.gcd F₀ F₁ = if P.p % 3 = 2 then 3 else 1 := by
    have hgcd_dvd3 : Nat.gcd F₀ F₁ ∣ 3 := by
      have hg0 : Nat.gcd F₀ F₁ ∣ Q + 1 :=
        dvd_trans (Nat.gcd_dvd_left F₀ F₁) ⟨2, by rw [mul_comm, h2F₀]⟩
      have hg1 : Nat.gcd F₀ F₁ ∣ F₁ := Nat.gcd_dvd_right F₀ F₁
      have hid : F₁ + (Q + 1) * 2 = Q * (Q + 1) + 3 := by
        dsimp only [F₁]
        zify [hQ_le_sq]
        ring
      have hg_sum : Nat.gcd F₀ F₁ ∣ Q * (Q + 1) + 3 := by
        rw [← hid]
        exact dvd_add hg1 (dvd_mul_of_dvd_left hg0 2)
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg0 Q)).mp hg_sum
    have hg_cases : Nat.gcd F₀ F₁ = 1 ∨ Nat.gcd F₀ F₁ = 3 := by
      have hpos : 0 < Nat.gcd F₀ F₁ := Nat.gcd_pos_of_pos_right F₀ (by omega)
      have hle : Nat.gcd F₀ F₁ ≤ 3 := Nat.le_of_dvd (by decide) hgcd_dvd3
      have hne2 : Nat.gcd F₀ F₁ ≠ 2 := fun h2 ↦ by
        rw [h2] at hgcd_dvd3
        exact absurd hgcd_dvd3 (by decide)
      omega
    by_cases hp3_2 : P.p % 3 = 2
    · simp only [hp3_2, ↓reduceIte]
      have hQ3_2 : Q % 3 = 2 := by rw [hQ3, hp3_2]
      have h3_Q1 : 3 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rw [← h2F₀] at h3_Q1
      have h3F₀ : 3 ∣ F₀ := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_Q1
      have h3F₁ : 3 ∣ F₁ := by
        have h9 := ((quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.2.1 hQ3_2).2
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h3_dvd_gcd : 3 ∣ Nat.gcd F₀ F₁ := Nat.dvd_gcd h3F₀ h3F₁
      have hle : Nat.gcd F₀ F₁ ≤ 3 := Nat.le_of_dvd (by decide) hgcd_dvd3
      have hge : 3 ≤ Nat.gcd F₀ F₁ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right F₀ (by omega)) h3_dvd_gcd
      omega
    · simp only [hp3_2, ↓reduceIte]
      have hQ3_ne0 : Q % 3 ≠ 0 := by
        rw [hQ3]
        intro h0
        exact hp_ndvd3 (Nat.dvd_of_mod_eq_zero h0)
      have hQ3_1 : Q % 3 = 1 := by omega
      have h3_ndvd_F₁ : ¬ (3 ∣ F₁) :=
        ((quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.1 hQ3_1).1
      rcases hg_cases with h1 | h3
      · exact h1
      · exfalso
        have h3F₁ : 3 ∣ F₁ := h3 ▸ Nat.gcd_dvd_right F₀ F₁
        exact h3_ndvd_F₁ h3F₁
  have hF0_pos : 0 < F₀ := by omega
  obtain ⟨s₀, y₀, hs₀_pos, hy₀_pos, hy₀_eq, hs₀_sf⟩ := Nat.sq_mul_squarefree_of_pos hF0_pos
  have hF0_fac : F₀ = s₀ * y₀ ^ 2 := by rw [← hy₀_eq, mul_comm]
  have hA₀_pos : 0 < A₀ := by
    have hAB_pos : 0 < σ 1 (P.p ^ (k - 1)) := by rw [hA_fac]; exact Nat.mul_pos hsA_pos (pow_pos hx_pos 2)
    rw [hA_split] at hAB_pos
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hAB_pos; omega
  have hgcd_A0_F2 : ∀ q : ℕ, q.Prime → q ∣ A₀ → q ∣ F₂ → q = 3 := by
    intro q hq hqA0 hqF2
    have h1 : 1 + (P.p - 1) * A₀ = Q := by
      have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr1
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
      rwa [hsub] at h
    have hq_Q1 : q ∣ Q - 1 := by
      have hQ1_eq : Q - 1 = (P.p - 1) * A₀ := by omega
      rw [hQ1_eq]
      exact dvd_mul_of_dvd_right hqA0 (P.p - 1)
    have hF2_id : F₂ = (Q - 1) * (Q + 2) + 3 := by
      dsimp only [F₂]
      zify [(by omega : 1 ≤ Q)]
      ring
    rw [hF2_id] at hqF2
    have hq_3 : q ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hq_Q1 (Q + 2))).mp hqF2
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq_3
  have hgcd_F0_F1 : ∀ q : ℕ, q.Prime → q ∣ F₀ → q ∣ F₁ → q = 3 := by
    intro q hq hq0 hq1
    have hqg : q ∣ Nat.gcd F₀ F₁ := Nat.dvd_gcd hq0 hq1
    rw [hgcd_F01] at hqg
    by_cases hp3_2 : P.p % 3 = 2
    · simp only [hp3_2, ↓reduceIte] at hqg
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqg
    · simp only [hp3_2, ↓reduceIte] at hqg
      exact absurd hqg hq.not_dvd_one
  have hF1_pos : 0 < F₁ := by omega
  have hF2_pos : 0 < F₂ := by omega
  have hs₂_dvd_pair : s₂ ∣ 3 * sA ∧ ((¬ (3 ∣ F₂) ∨ ¬ (3 ∣ A₀)) → s₂ ∣ sA) :=
    squarefree_factor_dvd_half_lbf hF2_pos hA₀_pos hs₂_pos hz₂_pos hsA_pos hx_pos hs₂_sf hsA_sf
      hF2_fac (by rw [mul_comm F₂ A₀, ← hA_split, hA_fac]) (fun q hq hq2 hq0 ↦
        hgcd_A0_F2 q hq hq0 hq2)
  have hs₁_dvd_pair : s₁ ∣ 3 * sB ∧ ((¬ (3 ∣ F₁) ∨ ¬ (3 ∣ F₀)) → s₁ ∣ sB) :=
    squarefree_factor_dvd_half_lbf hF1_pos hF0_pos hs₁_pos hz₁_pos hsB_pos hy_pos hs₁_sf hsB_sf
      hF1_fac (by
        have hB_fac' : (P.p ^ k + 1) / 2 = sB * y ^ 2 :=
          Nat.div_eq_of_eq_mul_left (by decide) (by linarith [hB_fac])
        rw [mul_comm F₁ F₀, ← hB_eq_F01, hB_fac'])
      (fun q hq hq1 hq0 ↦ hgcd_F0_F1 q hq hq0 hq1)
  have hbranch1 : P.p % 3 = 1 → s₁ ∣ sB ∧ 13 ≤ sB ∧
      (¬ (3 ∣ r) → s₂ ∣ sA ∧ s₁ * s₂ ∣ P.s) ∧
      (r = 1 → sA = s₂ ∧ x = z₂ ∧ P.s = s₀ * s₁ * s₂ ∧ P.v = y₀ * z₁ * z₂ ∧ s₁ * s₂ ∣ P.s) := by
    intro hp3_1
    have hQ3_1 : Q % 3 = 1 := by rw [hQ3, hp3_1]
    have hndvd3_F1 : ¬ (3 ∣ F₁) :=
      (quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.1 hQ3_1 |>.1
    have hs₁_dvd_sB : s₁ ∣ sB := hs₁_dvd_pair.2 (Or.inl hndvd3_F1)
    have hsB_ge13 : 13 ≤ sB := le_trans hs₁_ge13 (Nat.le_of_dvd hsB_pos hs₁_dvd_sB)
    have hnot3r : ¬ (3 ∣ r) → s₂ ∣ sA ∧ s₁ * s₂ ∣ P.s := by
      intro hr3
      have hndvd3_A0 : ¬ (3 ∣ A₀) := by
        dsimp only [A₀]
        have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr1
        rw [sigma_one_prime_pow P.hp_prime, hr_sub]
        have hsum_mod3 : (∑ i ∈ Finset.range r, P.p ^ i) % 3 = r % 3 := by
          have hpow : ∀ i : ℕ, P.p ^ i % 3 = 1 := by
            intro i
            rw [Nat.pow_mod, hp3_1, one_pow]
            decide
          have hgen : ∀ m : ℕ, (∑ i ∈ Finset.range m, P.p ^ i) % 3 = m % 3 := by
            intro m
            induction m with
            | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
            | succ m ih =>
              rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow m]
              have hm3 : m % 3 < 3 := Nat.mod_lt m (by decide)
              omega
          exact hgen r
        exact fun h3 ↦ hr3 (Nat.dvd_of_mod_eq_zero (by
          have hmod0 : (∑ i ∈ Finset.range r, P.p ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
          omega))
      have hs₂_dvd_sA : s₂ ∣ sA := hs₂_dvd_pair.2 (Or.inr hndvd3_A0)
      have hprod_dvd : s₁ * s₂ ∣ P.s := by
        rw [hs_eq, mul_comm sA sB]
        exact Nat.mul_dvd_mul hs₁_dvd_sB hs₂_dvd_sA
      exact ⟨hs₂_dvd_sA, hprod_dvd⟩
    have hr1_eq : r = 1 →
        sA = s₂ ∧ x = z₂ ∧ P.s = s₀ * s₁ * s₂ ∧ P.v = y₀ * z₁ * z₂ ∧ s₁ * s₂ ∣ P.s := by
      intro hr_one
      have hA_eq_F2 : sA * x ^ 2 = s₂ * z₂ ^ 2 := by
        rw [← hA_fac, hA_split]
        dsimp only [A₀]
        rw [hr_one, Nat.sub_self, pow_zero]
        have hσ1 : σ 1 1 = 1 := by rw [sigma_one_apply]; decide
        rw [hσ1, one_mul]
        exact hF2_fac
      have hsA_eq : sA = s₂ := eq_of_squarefree_mul_sq_eq_lbf hsA_sf hs₂_sf hx_pos hz₂_pos hA_eq_F2
      have hx_eq : x = z₂ := by
        have hsq : x ^ 2 = z₂ ^ 2 := by
          rw [hsA_eq] at hA_eq_F2
          exact Nat.mul_left_cancel hs₂_pos hA_eq_F2
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have hcop_F01 : Nat.Coprime F₀ F₁ := by
        rw [Nat.coprime_iff_gcd_eq_one, hgcd_F01]
        have hne2 : P.p % 3 ≠ 2 := by omega
        simp only [hne2, ↓reduceIte]
      have hB_eq_F01_sq : (s₀ * s₁) * (y₀ * z₁) ^ 2 = sB * y ^ 2 := by
        have hB_fac' : (P.p ^ k + 1) / 2 = sB * y ^ 2 :=
          Nat.div_eq_of_eq_mul_left (by decide) (by linarith [hB_fac])
        calc
          (s₀ * s₁) * (y₀ * z₁) ^ 2 = (s₀ * y₀ ^ 2) * (s₁ * z₁ ^ 2) := by ring
          _ = F₀ * F₁ := by rw [← hF0_fac, ← hF1_fac]
          _ = (P.p ^ k + 1) / 2 := hB_eq_F01.symm
          _ = sB * y ^ 2 := hB_fac'
      have hcop_s01 : Nat.Coprime s₀ s₁ :=
        (hcop_F01.coprime_dvd_left ⟨y₀ ^ 2, hF0_fac⟩).coprime_dvd_right ⟨z₁ ^ 2, hF1_fac⟩
      have hs01_sf : Squarefree (s₀ * s₁) := (Nat.squarefree_mul hcop_s01).mpr ⟨hs₀_sf, hs₁_sf⟩
      have hsB_eq : sB = s₀ * s₁ :=
        (eq_of_squarefree_mul_sq_eq_lbf hs01_sf hsB_sf (Nat.mul_pos hy₀_pos hz₁_pos) hy_pos
          hB_eq_F01_sq).symm
      have hy_eq : y = y₀ * z₁ := by
        have hsq : (y₀ * z₁) ^ 2 = y ^ 2 := by
          rw [← hsB_eq] at hB_eq_F01_sq
          exact Nat.mul_left_cancel hsB_pos hB_eq_F01_sq
        exact (Nat.pow_left_injective (by decide : 2 ≠ 0) hsq).symm
      have hPs_eq : P.s = s₀ * s₁ * s₂ := by rw [hs_eq, hsA_eq, hsB_eq]; ring
      have hPv_eq : P.v = y₀ * z₁ * z₂ := by rw [hv_eq, hx_eq, hy_eq]; ring
      have hprod_dvd : s₁ * s₂ ∣ P.s := by rw [hPs_eq]; exact ⟨s₀, by ring⟩
      exact ⟨hsA_eq, hx_eq, hPs_eq, hPv_eq, hprod_dvd⟩
    exact ⟨hs₁_dvd_sB, hsB_ge13, hnot3r, hr1_eq⟩
  have hbranch2 : P.p % 3 = 2 → 3 ∣ s₁ ∧ 7 ≤ s₂ ∧ s₂ ∣ sA ∧ 7 ≤ sA ∧ ¬ (3 ∣ sA) ∧ 91 ≤ P.s := by
    intro hp3_2
    have hQ3_2 : Q % 3 = 2 := by rw [hQ3, hp3_2]
    obtain ⟨h3s1, hns2, hs₂_ge7, hs₁_ge21, _⟩ := hs12_mod3_2 hQ3_2
    have hndvd3_F2 : ¬ (3 ∣ F₂) :=
      (quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.2.1 hQ3_2 |>.1
    have hs₂_dvd_sA : s₂ ∣ sA := hs₂_dvd_pair.2 (Or.inl hndvd3_F2)
    have hsA_ge7 : 7 ≤ sA := le_trans hs₂_ge7 (Nat.le_of_dvd hsA_pos hs₂_dvd_sA)
    have hndvd3_A : ¬ (3 ∣ σ 1 (P.p ^ (k - 1))) := by
      have hk_sub : k - 1 + 1 = k := by omega
      rw [sigma_one_prime_pow P.hp_prime, hk_sub]
      have hmod1 := sum_pow_mod_three_eq_one_lbf hp3_2 hk_odd
      exact fun h3 ↦ by omega
    have hndvd3_sA : ¬ (3 ∣ sA) := fun h3sA ↦ hndvd3_A (dvd_trans h3sA ⟨x ^ 2, hA_fac⟩)
    obtain ⟨s₁', hs₁'⟩ := h3s1
    have hs₁'_ge7 : 7 ≤ s₁' := by omega
    have hs₁'_sf : Squarefree s₁' := hs₁_sf.squarefree_of_dvd ⟨3, by rw [hs₁', mul_comm]⟩
    have hndvd3_s₁' : ¬ (3 ∣ s₁') := fun h3 ↦ by
      rw [hs₁'] at hs₁_sf
      obtain ⟨u, rfl⟩ := h3
      exact Nat.prime_three.not_isUnit (hs₁_sf 3 ⟨u, by ring⟩)
    have hs₁'_dvd_sB : s₁' ∣ sB := by
      have h3dvd : 3 * s₁' ∣ 3 * sB := by
        rw [← hs₁']
        exact hs₁_dvd_pair.1
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h3dvd
    have hsB_ge7 : 7 ≤ sB := le_trans hs₁'_ge7 (Nat.le_of_dvd hsB_pos hs₁'_dvd_sB)
    have hcop_s2_s1' : Nat.Coprime s₂ s₁' :=
      (hcop_sAB.coprime_dvd_left hs₂_dvd_sA).coprime_dvd_right hs₁'_dvd_sB
    have hs₁'_odd : Odd s₁' := odd_of_dvd_odd_lbf hs₁_odd ⟨3, by rw [hs₁', mul_comm]⟩
    have hs₁'_ne1 : s₁' ≠ 1 := by omega
    have hs₁'_pf : ∀ q : ℕ, q.Prime → q ∣ s₁' → q = 3 ∨ q % 6 = 1 := fun q hq hq' ↦
      (quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.1 q hq
        (Or.inl (dvd_trans hq' (dvd_trans ⟨3, by rw [hs₁', mul_comm]⟩ ⟨z₁ ^ 2, hF1_fac⟩)))
    have hs₂_pf : ∀ q : ℕ, q.Prime → q ∣ s₂ → q = 3 ∨ q % 6 = 1 := fun q hq hq' ↦
      (quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.1 q hq
        (Or.inr (dvd_trans hq' ⟨z₂ ^ 2, hF2_fac⟩))
    have hge13 : 13 ≤ s₂ ∨ 13 ≤ s₁' := by
      by_contra hlt
      push Not at hlt
      have hs₂_eq7 : s₂ = 7 := by
        by_contra hne7
        have := (squarefree_odd_prime_factors_mod_six_eq_one_lbf hs₂_sf hs₂_odd (by omega)
          hns2 hs₂_pf).2 hne7
        omega
      have hs₁'_eq7 : s₁' = 7 := by
        by_contra hne7
        have := (squarefree_odd_prime_factors_mod_six_eq_one_lbf hs₁'_sf hs₁'_odd hs₁'_ne1
          hndvd3_s₁' hs₁'_pf).2 hne7
        omega
      rw [hs₂_eq7, hs₁'_eq7] at hcop_s2_s1'
      exact absurd hcop_s2_s1' (by decide)
    have h91 : 91 ≤ P.s := by
      rw [hs_eq]
      rcases hge13 with h2_13 | h1_13
      · have hsA_ge13 : 13 ≤ sA := le_trans h2_13 (Nat.le_of_dvd hsA_pos hs₂_dvd_sA)
        calc
          91 = 13 * 7 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul hsA_ge13 hsB_ge7
      · have hsB_ge13 : 13 ≤ sB := le_trans h1_13 (Nat.le_of_dvd hsB_pos hs₁'_dvd_sB)
        calc
          91 = 7 * 13 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul hsA_ge7 hsB_ge13
    exact ⟨⟨s₁', hs₁'⟩, hs₂_ge7, hs₂_dvd_sA, hsA_ge7, hndvd3_sA, h91⟩
  have hp3_cases : P.p % 3 = 1 ∨ P.p % 3 = 2 := by omega
  have hsB_ge7 : 7 ≤ sB := by
    rcases hp3_cases with hp3_1 | hp3_2
    · exact le_trans (by decide : 7 ≤ 13) (hbranch1 hp3_1).2.1
    · obtain ⟨h3s1, _, _, _, _, _⟩ := hbranch2 hp3_2
      obtain ⟨s₁', hs₁'⟩ := h3s1
      have hs₁'_ge7 : 7 ≤ s₁' := by
        have := (hs12_mod3_2 (by rw [hQ3, hp3_2])).2.2.2.1
        omega
      have hs₁'_dvd_sB : s₁' ∣ sB := by
        have h3dvd : 3 * s₁' ∣ 3 * sB := by
          rw [← hs₁']
          exact hs₁_dvd_pair.1
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h3dvd
      exact le_trans hs₁'_ge7 (Nat.le_of_dvd hsB_pos hs₁'_dvd_sB)
  have hsB_ne1 : sB ≠ 1 := by omega
  have hsB_ω1 : 1 ≤ omega sB := by
    unfold omega
    exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hs_ge39 : 39 ≤ P.s := by
    rcases hp3_cases with hp3_1 | hp3_2
    · rw [hs_eq]
      calc
        39 = 3 * 13 := by decide
        _ ≤ sA * sB := Nat.mul_le_mul hsA_ge3 (hbranch1 hp3_1).2.1
    · exact le_trans (by decide : 39 ≤ 91) (hbranch2 hp3_2).2.2.2.2.2
  have hs_ge21 : 21 ≤ P.s := by omega
  have hs_ge7 : 7 ≤ P.s := by omega
  have hω_s : 2 ≤ omega P.s := by
    have hsA_ω1 : 1 ≤ omega sA := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hdisj : Disjoint sA.primeFactors sB.primeFactors := by
      refine Finset.disjoint_left.mpr fun q hqA hqB ↦ ?_
      have hqp := Nat.prime_of_mem_primeFactors hqA
      have hqg : q ∣ Nat.gcd sA sB :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqA) (Nat.dvd_of_mem_primeFactors hqB)
      rw [hcop_sAB.gcd_eq_one] at hqg
      exact hqp.not_dvd_one hqg
    have hcard : (sA * sB).primeFactors.card = sA.primeFactors.card + sB.primeFactors.card := by
      rw [Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint hdisj]
    have hωA' : 1 ≤ sA.primeFactors.card := hsA_ω1
    have hωB' : 1 ≤ sB.primeFactors.card := hsB_ω1
    unfold omega
    rw [hs_eq, hcard]
    omega
  have hs_dvd_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
  have hd_pos : 0 < P.index := index_pos_lbf P
  have hd_ge39 : 39 ≤ P.index := le_trans hs_ge39 (Nat.le_of_dvd hd_pos hs_dvd_d)
  have hω_d : 2 ≤ omega P.index := by
    have hsub : P.s.primeFactors ⊆ P.index.primeFactors := fun q hq ↦
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_d,
          hd_pos.ne'⟩
    exact le_trans hω_s (Finset.card_le_card hsub)
  have hs_dvd_rad_d : P.s ∣ radical P.index := by
    have hrad_s : radical P.s = P.s := by
      unfold radical
      exact Nat.prod_primeFactors_of_squarefree P.hs_squarefree
    rw [← hrad_s]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun q hq ↦
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_d,
          hd_pos.ne'⟩
  have hs12_dvd_3s : s₁ * s₂ ∣ 3 * P.s := by
    rw [hs_eq]
    rcases hp3_cases with hp3_1 | hp3_2
    · have hs₁_sB : s₁ ∣ sB := (hbranch1 hp3_1).1
      calc
        s₁ * s₂ ∣ sB * (3 * sA) := Nat.mul_dvd_mul hs₁_sB hs₂_dvd_pair.1
        _ = 3 * (sA * sB) := by ring
    · have hs₂_sA : s₂ ∣ sA := (hbranch2 hp3_2).2.2.1
      calc
        s₁ * s₂ ∣ (3 * sB) * sA := Nat.mul_dvd_mul hs₁_dvd_pair.1 hs₂_sA
        _ = 3 * (sA * sB) := by ring
  have hs12_dvd_3rad : s₁ * s₂ ∣ 3 * radical P.index :=
    dvd_trans hs12_dvd_3s (Nat.mul_dvd_mul_left 3 hs_dvd_rad_d)
  have hpk1_fac : P.p ^ k + 1 = 2 * sB * y ^ 2 := by
    rw [hB_fac]
  exact ⟨hr_odd, hr1, h3r, hα_eq, hQ4, hQ3, hA_split, hB_split, hσ_eq,
    hcop_A0_F0, hcop_A0_F1, hcop_F0_F2, hcop_F12, hgcd_F01,
    s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
    hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, hcop_s12, hcop_sAB,
    hF0_fac, hF1_fac, hF2_fac, hA_fac, hpk1_fac, hs_eq, hv_eq,
    hs12_dvd_3s, hs12_dvd_3rad, hs₁_ge13, hs₂_ge3, h39_s12, hω_s12,
    hsA_ge3, hsB_ge7, hsB_ω1, hsB_ne1, hs_ge39, hs_ge21, hs_ge7, hω_s, hd_ge39, hω_d,
    hbranch1, hbranch2⟩

/-- **[Bloc 1 — Théorème 3 (100 % `ℕ`)]** Spécialisation exacte de la 3-factorisation
cyclotomique au cas `P.α = 5` (`k = 3`, `r = 1`, `Q = P.p`, `σ 1 (P.p ^ 0) = 1`) :
`P.s = s₂ * sB`, `P.v = z₂ * y`, `sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2`, `39 ≤ P.s`,
`2 ≤ omega P.s`, et `P.p % 3 = 1 → P.s = s₀ * s₁ * s₂ ∧ P.v = y₀ * z₁ * z₂`. -/
theorem alpha_five_exact_three_factorization
    (n : ℕ) (P : OddPerfectParams n) (hα5 : P.α = 5) :
    ∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
      0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
      2 * P.s * P.v ^ 2 = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) ∧
      (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
      P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
      P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
      P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
      sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
      P.s = s₂ * sB ∧ P.v = z₂ * y ∧
      13 ≤ s₁ ∧ 3 ≤ s₂ ∧ Nat.Coprime s₁ s₂ ∧ 39 ≤ s₁ * s₂ ∧ 21 ≤ s₁ * s₂ ∧ 2 ≤ omega (s₁ * s₂) ∧
      7 ≤ sB ∧ 39 ≤ P.s ∧ 2 ≤ omega P.s ∧ 39 ≤ P.index ∧
      (P.p % 3 = 1 → 3 ∣ s₂ ∧ P.s = s₀ * s₁ * s₂ ∧ P.v = y₀ * z₁ * z₂ ∧ 13 ≤ sB ∧ s₁ * s₂ ∣ P.s) ∧
      (P.p % 3 = 2 → 3 ∣ s₁ ∧ 7 ≤ s₂ ∧ ¬ (3 ∣ s₂) ∧ 91 ≤ P.s) := by
  have hk_eq : (P.α + 1) / 2 = 3 := by omega
  have hr_eq : (P.α + 1) / 2 / 3 = 1 := by omega
  have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hk_eq]
  obtain ⟨_, _, _, _, _, _, hA_split, _, hσ_eq, _, _, _, _, _,
      s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, hcop_s12, _,
      hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, _, _,
      hs₁_ge13, hs₂_ge3, h39_s12, hω_s12, _, hsB_ge7, _, _, hs_ge39, _, _, hω_s, hd_ge39, _,
      hbranch1, hbranch2⟩ :=
    alpha_mod_six_eq_five_three_factorization n P (by omega) hk3
  have h33 : 3 / 3 = 1 := by decide
  simp only [hk_eq, h33, pow_one, Nat.sub_self, pow_zero] at hA_split hσ_eq hF0_fac hF1_fac hF2_fac hA_fac hB_fac
  have hσ1 : σ 1 1 = 1 := by rw [sigma_one_apply]; decide
  simp only [hσ1, one_mul] at hA_split hσ_eq
  have hsA_eq_s2 : sA = s₂ := by
    have heq : sA * x ^ 2 = s₂ * z₂ ^ 2 := by rw [← hA_fac, hA_split, ← hF2_fac]
    exact eq_of_squarefree_mul_sq_eq_lbf hsA_sf hs₂_sf hx_pos hz₂_pos heq
  have hx_eq_z2 : x = z₂ := by
    have heq : s₂ * x ^ 2 = s₂ * z₂ ^ 2 := by
      rw [← hsA_eq_s2, ← hA_fac, hA_split, hF2_fac, hsA_eq_s2]
    have hsq : x ^ 2 = z₂ ^ 2 := Nat.mul_left_cancel hs₂_pos heq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have hPs : P.s = s₂ * sB := by rwa [← hsA_eq_s2]
  have hPv : P.v = z₂ * y := by rwa [← hx_eq_z2]
  have hsBy2 : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 := by
    have h2 : 2 * (sB * y ^ 2) = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by
      have hp_le_sq : P.p ≤ P.p ^ 2 := by
        calc
          P.p = P.p * 1 := (mul_one P.p).symm
          _ ≤ P.p * P.p := Nat.mul_le_mul_left P.p P.hp_prime.one_le
          _ = P.p ^ 2 := (sq P.p).symm
      have h3 : P.p ^ 3 + 1 = (P.p + 1) * (P.p ^ 2 - P.p + 1) := by
        zify [hp_le_sq]
        ring
      have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by
        have := P.hp4
        omega
      calc
        2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
        _ = P.p ^ 3 + 1 := hB_fac.symm
        _ = (P.p + 1) * (P.p ^ 2 - P.p + 1) := h3
        _ = (2 * ((P.p + 1) / 2)) * (P.p ^ 2 - P.p + 1) := by rw [h2F0]
        _ = 2 * ((s₀ * y₀ ^ 2) * (s₁ * z₁ ^ 2)) := by rw [hF0_fac, hF1_fac]; ring
        _ = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by ring
    omega
  refine ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
    hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
    hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hσ_eq, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
    hPs, hPv, hs₁_ge13, hs₂_ge3, hcop_s12, h39_s12, by omega, hω_s12,
    hsB_ge7, hs_ge39, hω_s, hd_ge39, ?_, ?_⟩
  · intro hp3_1
    have hbr := hbranch1 hp3_1
    have hQ2 : 2 ≤ P.p := P.hp_prime.two_le
    have h3_s2 : 3 ∣ s₂ := by
      have h := (quad_pm_self_add_one_not_square_and_bounds P.p hQ2 P.hp4).2.2.2.2.2.2.2.1 hp3_1
      exact three_dvd_of_mod_nine_eq_three_sq_mul_lbf hF2_fac h.2
    obtain ⟨_, _, hPs_eq, hPv_eq, hs12_dvd⟩ := hbr.2.2.2 hr_eq
    exact ⟨h3_s2, hPs_eq, hPv_eq, hbr.2.1, hs12_dvd⟩
  · intro hp3_2
    have hbr := hbranch2 hp3_2
    have hns2 : ¬ (3 ∣ s₂) := fun h3s2 ↦ hbr.2.2.2.2.1 (dvd_trans h3s2 hbr.2.2.1)
    exact ⟨hbr.1, hbr.2.1, hns2, hbr.2.2.2.2.2⟩

/-- **[Bloc 1 — Théorème 4 (100 % `ℕ`)]** Obstructions de Sylvester (`105 ∤ n`) et congruences
de Roberts (`n % 36 = 9`, `n % 468 = 117`, `n % 324 = 81`) dans le régime `5 ≤ P.α` avec
`3 ∣ (P.α + 1) / 2` (`α ≡ 5 [MOD 6]`) : `3 ∣ P.m`, `3 ∣ n`, `P.p ≠ 5`, `13 ≤ P.p`,
dichotomie `P.p % 7` et `5 ∣ n → 9 * radical P.m ≤ P.m`. -/
theorem alpha_mod_six_eq_five_sylvester_and_roberts
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧ P.p ≠ 5 ∧ 13 ≤ P.p ∧
    (P.p % 7 ≠ 1 → 7 ∣ n ∧ ¬ (5 ∣ n)) ∧
    (5 ∣ n → P.p % 7 = 1 ∧ ¬ (7 ∣ n) ∧ 9 * radical P.m ≤ P.m) ∧
    (P.m.factorization 3 = 1 → 13 ∣ n ∧ n % 468 = 117) ∧
    (2 ≤ P.m.factorization 3 → n % 324 = 81) := by
  set k := (P.α + 1) / 2
  set r := k / 3
  set Q := P.p ^ r
  obtain ⟨hr_odd, hr1, h3r, _, hQ4, hQ3, _, _, hσ_eq, _⟩ :=
    alpha_mod_six_eq_five_three_factorization n P hα5 hk3
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hQ2 : 2 ≤ Q := by
    calc
      2 ≤ P.p := P.hp_prime.two_le
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ Q := Nat.pow_le_pow_right P.hp_prime.pos hr1
  have h3_dvd_2sv2 : 3 ∣ 2 * P.s * P.v ^ 2 := by
    rw [hσ_eq]
    have hp3_cases : P.p % 3 = 1 ∨ P.p % 3 = 2 := by
      have hp_ne3 : P.p ≠ 3 := by omega
      have h3p : ¬ (3 ∣ P.p) := fun h3 ↦
        hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3).symm
      omega
    rcases hp3_cases with hp3_1 | hp3_2
    · have hQ3_1 : Q % 3 = 1 := by rw [hQ3, hp3_1]
      have hmod9 := ((quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.1 hQ3_1).2
      have h3_F2 : 3 ∣ Q ^ 2 + Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right h3_F2 _
    · have hQ3_2 : Q % 3 = 2 := by rw [hQ3, hp3_2]
      have hmod9 := ((quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4).2.2.2.2.2.2.2.2.1 hQ3_2).2
      have h3_F1 : 3 ∣ Q ^ 2 - Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_F1 _) _
  have h3_dvd_sv2 : 3 ∣ P.s * P.v ^ 2 :=
    (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
      (by rwa [show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring] at h3_dvd_2sv2)
  have h3_dvd_m : 3 ∣ P.m := by
    rcases Nat.prime_three.dvd_mul.mp h3_dvd_sv2 with h3s | h3v2
    · exact dvd_trans h3s ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
    · have h3v : 3 ∣ P.v := Nat.prime_three.dvd_of_dvd_pow h3v2
      exact dvd_trans h3v ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
  have h3_dvd_n : 3 ∣ n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_trans h3_dvd_m (dvd_pow_self P.m (by decide))) _
  have hσ_dvd_2n : σ 1 (P.p ^ P.α) ∣ 2 * n := by
    have hmul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
      rw [P.hsigma_p, P.hsigma_m]
      conv_rhs => rw [P.hn_eq]
      ring
    exact ⟨σ 1 (P.m ^ 2), hmul.symm⟩
  have hrob := (roberts_touchard_congruence_refinement n hodd hperf P).2.2 h3_dvd_n
  have hp_ne5 : P.p ≠ 5 := by
    intro hp5_eq
    have h5_dvd_n : 5 ∣ n := by
      rw [P.hn_eq, hp5_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by have := P.hα4; omega)) _
    have hpk_eq : P.p ^ k + 1 = (5 ^ 3) ^ r + 1 := by
      have hk_pow : P.p ^ k = (5 ^ 3) ^ r := by
        rw [hp5_eq]
        dsimp only [k]
        rw [← h3r, pow_mul]
      rw [hk_pow]
    have hdvd : 5 ^ 3 + 1 ∣ (5 ^ 3) ^ r + 1 := add_one_dvd_pow_add_one_of_odd_lbf hr_odd
    have h7_dvd_pk1 : 7 ∣ P.p ^ k + 1 := dvd_trans (by decide : 7 ∣ 5 ^ 3 + 1) (by rwa [hpk_eq])
    have hk_eq2 : 2 * k = P.α + 1 := by have := P.hα4; omega
    have hpk1_dvd_σ : P.p ^ k + 1 ∣ σ 1 (P.p ^ P.α) := by
      have hα_2k : P.α = 2 * k - 1 := by omega
      rw [hα_2k, sigma_one_prime_pow_factor_half_lbf P.hp_prime (by omega)]
      exact dvd_mul_left _ _
    have h7_dvd_2n : 7 ∣ 2 * n := dvd_trans h7_dvd_pk1 (dvd_trans hpk1_dvd_σ hσ_dvd_2n)
    have h7_dvd_n : 7 ∣ n := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left h7_dvd_2n
    have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd_n
    have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd_n
    exact sylvester_not_dvd_105 n hodd hperf h105
  have hp13 : 13 ≤ P.p := by
    have hne7 : P.p ≠ 7 := by have := P.hp4; omega
    have hne9 : P.p ≠ 9 := fun h9 ↦ by
      have h9p : Nat.Prime 9 := h9 ▸ P.hp_prime
      exact (by decide : ¬ Nat.Prime 9) h9p
    have hne11 : P.p ≠ 11 := by have := P.hp4; omega
    have hp4 := P.hp4
    omega
  have hp_mod7_imp : P.p % 7 ≠ 1 → 7 ∣ n ∧ ¬ (5 ∣ n) := by
    intro hp7
    have hp_ne7 : P.p ≠ 7 := by have := P.hp4; omega
    have h7_ndvd_p : ¬ (7 ∣ P.p) := fun h7p ↦
      hp_ne7 ((Nat.prime_dvd_prime_iff_eq Nat.prime_seven P.hp_prime).mp h7p).symm
    have hp6_mod7 : P.p ^ 6 % 7 = 1 := by
      have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      have hp_zmod : (P.p : ZMod 7) ≠ 0 := fun h0 ↦ h7_ndvd_p ((ZMod.natCast_eq_zero_iff P.p 7).mp h0)
      have hpow6 : (P.p : ZMod 7) ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one hp_zmod
      have hcast : ((P.p ^ 6 : ℕ) : ZMod 7) = (1 : ℕ) := by simpa only [Nat.cast_pow, Nat.cast_one] using hpow6
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      simpa only [Nat.ModEq] using hmod
    have h7_dvd_p6 : 7 ∣ P.p ^ 6 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hp6_dvd_pα1 : P.p ^ 6 - 1 ∣ P.p ^ (P.α + 1) - 1 := by
      have h6_dvd : 6 ∣ P.α + 1 := by
        have h1 : 2 * k = P.α + 1 := by have := P.hα4; omega
        dsimp only [k] at h1
        rw [← h1, ← h3r]
        exact ⟨r, by ring⟩
      rcases h6_dvd with ⟨t, ht⟩
      rw [ht, pow_mul]
      exact (Nat.sub_dvd_pow_sub_pow (P.p ^ 6) 1 t).trans (by rw [one_pow])
    have h7_dvd_geom : 7 ∣ (P.p - 1) * σ 1 (P.p ^ P.α) := by
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have h1le : 1 ≤ P.p ^ (P.α + 1) := pow_pos P.hp_prime.pos _
      have heq : (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (P.α + 1) - 1 := by omega
      rw [heq]
      exact dvd_trans h7_dvd_p6 hp6_dvd_pα1
    have hcop7_p1 : Nat.Coprime 7 (P.p - 1) :=
      Nat.prime_seven.coprime_iff_not_dvd.mpr fun h7_p1 ↦ hp7 (by omega)
    have h7_dvd_σ : 7 ∣ σ 1 (P.p ^ P.α) := hcop7_p1.dvd_of_dvd_mul_left h7_dvd_geom
    have h7_dvd_n : 7 ∣ n := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left (dvd_trans h7_dvd_σ hσ_dvd_2n)
    refine ⟨h7_dvd_n, fun h5_dvd_n ↦ ?_⟩
    have h21 : 21 ∣ n := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3_dvd_n h7_dvd_n
    have h105 : 105 ∣ n := (by decide : Nat.Coprime 21 5).mul_dvd_of_dvd_of_dvd h21 h5_dvd_n
    exact sylvester_not_dvd_105 n hodd hperf h105
  have h5_imp : 5 ∣ n → P.p % 7 = 1 ∧ ¬ (7 ∣ n) ∧ 9 * radical P.m ≤ P.m := by
    intro h5_dvd_n
    have h7_ndvd_n : ¬ (7 ∣ n) := fun h7_dvd_n ↦ by
      have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd_n
      have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd_n
      exact sylvester_not_dvd_105 n hodd hperf h105
    have hp7 : P.p % 7 = 1 := by
      by_contra hne1
      exact h7_ndvd_n (hp_mod7_imp hne1).1
    exact ⟨hp7, h7_ndvd_n, nine_mul_radical_m_le_of_not_seven_dvd n hodd hperf P h7_ndvd_n⟩
  exact ⟨h3_dvd_m, h3_dvd_n, hrob.1, hp_ne5, hp13, hp_mod7_imp, h5_imp,
    fun hm1 ↦ ⟨(hrob.2.1 hm1).1, (hrob.2.1 hm1).2.1⟩, hrob.2.2⟩

/-! ### Bloc 2 — Structure cyclotomique demi-équation, obstructions mod 3 / mod 8 et indice (`100 % ℕ`/`ℤ`) -/

private theorem prime_dvd_finset_prod_int_lbf {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    {q : ℕ} (hq : q.Prime) (hdvd : (q : ℤ) ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, (q : ℤ) ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Int.natCast_dvd_natCast.mp hdvd) hq.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hq_int.dvd_or_dvd hdvd with hda | hds
    · exact ⟨a, Finset.mem_insert_self a s, hda⟩
    · obtain ⟨i, hi, hdi⟩ := ih hds
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private theorem mod_nine_pow_odd_not_three_dvd_lbf {p k : ℕ}
    (hp3 : p % 3 = 2) (hp9 : p % 9 ≠ 8) (hk : Odd k) (hk3 : ¬ (3 ∣ k)) :
    ¬ (9 ∣ p ^ k + 1) := by
  have hp9_cases : p % 9 = 2 ∨ p % 9 = 5 := by omega
  have hk6_cases : k % 6 = 1 ∨ k % 6 = 5 := by
    have hk2 := Nat.odd_iff.mp hk
    omega
  have hp6_mod9 : p ^ 6 % 9 = 1 := by
    rw [Nat.pow_mod]
    rcases hp9_cases with h | h <;> rw [h]
  have hk_split : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
  have hpk_mod9 : p ^ k % 9 = 2 ∨ p ^ k % 9 = 5 := by
    rw [hk_split, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 6) (k / 6) 9, hp6_mod9,
      one_pow, Nat.one_mod, one_mul, Nat.mod_mod, Nat.pow_mod p (k % 6) 9]
    rcases hp9_cases with h | h <;> rcases hk6_cases with hk1 | hk5
    · rw [h, hk1]; decide
    · rw [h, hk5]; decide
    · rw [h, hk1]; decide
    · rw [h, hk5]; decide
  intro h9
  have h0 : (p ^ k + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  omega

/-- **[Bloc 2 — Théorème 5 (100 % `ℕ`/`ℤ`)]** Dichotomie cyclotomique complète sur les deux
moitiés `σ 1 (P.p ^ (k - 1)) = sA * x ^ 2` et `P.p ^ k + 1 = 2 * sB * y ^ 2` lorsque `5 ≤ P.α`
(`k = (P.α + 1) / 2`) : facteurs `Φ_c(p)` (`c ∣ k`) sur `sA`, facteurs `p + 1` ou `Φ_{2*c}(p)`
(`c ∣ k`, `3 ≤ c`) sur `sB`, encadrements stricts et scission exacte `3 ∣ k` vs `¬ (3 ∣ k)`
(sans jamais affirmer `sB ≠ 1` lorsque `P.p % 8 = 1 ∧ ¬ (3 ∣ k)`). -/
theorem alpha_ge_five_cyclotomic_half_factorization
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    Odd k ∧ 3 ≤ k ∧ 2 * k = P.α + 1 ∧
    Nat.Coprime (σ 1 (P.p ^ (k - 1))) ((P.p ^ k + 1) / 2) ∧
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧ Odd sA ∧ Odd sB ∧ Odd x ∧ Odd y ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧
      P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      4 * sA * x ^ 2 < P.p ^ k ∧ P.p ^ (k - 1) < sA * x ^ 2 ∧
      sB * y ^ 2 < P.p ^ k ∧ P.p ^ k < 2 * sB * y ^ 2 ∧
      3 ≤ sA ∧ 1 ≤ omega sA ∧ Nat.Coprime sA (P.p + 1) ∧ ¬ (P.s ∣ P.p + 1) ∧
      (∀ q ∈ sA.primeFactors,
        ¬ (q ∣ P.p + 1) ∧
        ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
          (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
          (q % c = 1 ∨ q ∣ c)) ∧
      (∀ q ∈ sB.primeFactors,
        q ∣ P.p + 1 ∨
        ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
          (q : ℤ) ∣ (Polynomial.cyclotomic (2 * c) ℤ).eval (P.p : ℤ) ∧
          (q % (2 * c) = 1 ∨ q ∣ c)) ∧
      (3 ∣ k → 7 ≤ sB ∧ 39 ≤ P.s ∧ 2 ≤ omega P.s) ∧
      (¬ (3 ∣ k) → ¬ (3 ∣ sA) ∧ 5 ≤ sA ∧ (P.p % 3 = 1 → ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s))) := by
  intro k
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  obtain ⟨hk_odd, hk3, hk_eq, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
      hsA_sf, hsB_sf, hsA_odd, hsB_odd, hcop_sAB, hcop_xy, hs_eq, hv_eq, hA_fac, hB_fac,
      hsA_ge3, hsA_ω1, hcop_sA_p1, hs_ndvd_p1, hsA_pf, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  change 3 ≤ k at hk3
  obtain ⟨hsA_odd', hsB_odd', hx_odd, hy_odd, _, _, _, _, _, h4sAx2, hpk1_lt, hsBy2_lt,
      hpk_lt_2sBy2⟩ :=
    alpha_ge_five_half_factorization_mod_four_and_bounds n P hα5 sA sB x y
      hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac
  have hcop_AB : Nat.Coprime (σ 1 (P.p ^ (k - 1))) ((P.p ^ k + 1) / 2) := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hA_odd : Odd (σ 1 (P.p ^ (k - 1))) := by
      rw [hA_fac]
      exact hsA_odd.mul (hx_odd.pow)
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [show P.p ^ k + 1 = 2 * ((P.p ^ k + 1) / 2) by
        have hpk_odd : Odd (P.p ^ k) := hp_odd.pow
        have hpk2 : P.p ^ k % 2 = 1 := Nat.odd_iff.mp hpk_odd
        omega]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rwa [hsub] at h
    have hq_lhs : q ∣ (P.p - 1) * σ 1 (P.p ^ (k - 1)) := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * σ 1 (P.p ^ (k - 1)) + 2 = P.p ^ k + 1 := by
        have hpos : 1 ≤ P.p ^ k := pow_pos P.hp_prime.pos k
        omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  have hsA_pf' : ∀ q ∈ sA.primeFactors,
      ¬ (q ∣ P.p + 1) ∧
      ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
        (q % c = 1 ∨ q ∣ c) := by
    intro q hq
    obtain ⟨_, hndvd, c, hc_dvd, hc_odd, hc3, hq_phi, hmod⟩ := hsA_pf q hq
    refine ⟨hndvd, c, hc_dvd, hc_odd, hc3, hq_phi, ?_⟩
    rcases hmod with h1 | ⟨hqc, _, _⟩
    · exact Or.inl h1
    · exact Or.inr hqc
  have hsB_pf : ∀ q ∈ sB.primeFactors,
      q ∣ P.p + 1 ∨
      ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic (2 * c) ℤ).eval (P.p : ℤ) ∧
        (q % (2 * c) = 1 ∨ q ∣ c) := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sB : q ∣ sB := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_dvd_odd_lbf hsB_odd hq_dvd_sB
    have hq_dvd_pk1 : q ∣ P.p ^ k + 1 := dvd_trans hq_dvd_sB ⟨2 * y ^ 2, by rw [hB_fac]; ring⟩
    have hk_dvd_2k : k ∣ 2 * k := ⟨2, by ring⟩
    have hpoly := Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ hk_dvd_2k
      (by omega : 2 * k ≠ 0)
    have heval := congrArg (Polynomial.evalRingHom (P.p : ℤ)) hpoly
    simp only [map_mul, map_sub, map_pow, map_one, map_prod, Polynomial.coe_evalRingHom,
      Polynomial.eval_X] at heval
    have hdiff : (P.p : ℤ) ^ (2 * k) - 1 = ((P.p : ℤ) ^ k - 1) * ((P.p : ℤ) ^ k + 1) := by
      rw [two_mul, pow_add]
      ring
    have hpk_gt1 : (1 : ℤ) < (P.p : ℤ) ^ k := by
      have h1 : 1 < P.p ^ k := by
        calc
          1 < P.p := P.hp_prime.one_lt
          _ = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact_mod_cast h1
    have hne0 : (P.p : ℤ) ^ k - 1 ≠ 0 := by omega
    have hprod_eq :
        ∏ d ∈ (2 * k).divisors \ k.divisors, (Polynomial.cyclotomic d ℤ).eval (P.p : ℤ) =
          ((P.p ^ k + 1 : ℕ) : ℤ) := by
      have hmul_eq : ((P.p : ℤ) ^ k - 1) *
          ∏ d ∈ (2 * k).divisors \ k.divisors, (Polynomial.cyclotomic d ℤ).eval (P.p : ℤ) =
          ((P.p : ℤ) ^ k - 1) * ((P.p : ℤ) ^ k + 1) := heval.trans hdiff
      have hcancel := mul_left_cancel₀ hne0 hmul_eq
      push_cast
      exact hcancel
    have hq_dvd_prod :
        (q : ℤ) ∣ ∏ d ∈ (2 * k).divisors \ k.divisors, (Polynomial.cyclotomic d ℤ).eval (P.p : ℤ) := by
      rw [hprod_eq]
      exact Int.natCast_dvd_natCast.mpr hq_dvd_pk1
    obtain ⟨d, hd_mem, hq_phi⟩ := prime_dvd_finset_prod_int_lbf _ _ hq_prime hq_dvd_prod
    rcases Finset.mem_sdiff.mp hd_mem with ⟨hd_2k, hd_nk⟩
    have hd_dvd_2k : d ∣ 2 * k := Nat.dvd_of_mem_divisors hd_2k
    have hd_ndvd_k : ¬ (d ∣ k) := fun hd_k ↦
      hd_nk (Nat.mem_divisors.mpr ⟨hd_k, by omega⟩)
    have h2_dvd_d : 2 ∣ d := by
      by_contra h2nd
      have hcop_2d : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
      exact hd_ndvd_k (hcop_2d.dvd_of_dvd_mul_left hd_dvd_2k)
    obtain ⟨c, rfl⟩ := h2_dvd_d
    have hc_dvd_k : c ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd_dvd_2k
    have hc_odd : Odd c := odd_of_dvd_odd_lbf hk_odd hc_dvd_k
    have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd_k (by omega)
    by_cases hc1 : c = 1
    · left
      rw [hc1, mul_one] at hq_phi
      have hphi2 : (Polynomial.cyclotomic 2 ℤ).eval (P.p : ℤ) = ((P.p + 1 : ℕ) : ℤ) := by
        rw [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          Nat.cast_add, Nat.cast_one]
      rw [hphi2] at hq_phi
      exact Int.natCast_dvd_natCast.mp hq_phi
    · right
      have hc3 : 3 ≤ c := by
        have := Nat.odd_iff.mp hc_odd
        omega
      refine ⟨c, hc_dvd_k, hc_odd, hc3, hq_phi, ?_⟩
      rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one P.hp_prime hp_odd (by omega : 3 ≤ 2 * c)
          hq_prime hq_phi with hmod1 | ⟨hq_2c, _, _⟩
      · exact Or.inl hmod1
      · right
        have hcop_q2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2q ↦ by
          have := Nat.odd_iff.mp hq_odd
          have := Nat.mod_eq_zero_of_dvd h2q
          omega).symm
        exact hcop_q2.dvd_of_dvd_mul_left hq_2c
  have h3_dvd_k_imp : 3 ∣ k → 7 ≤ sB ∧ 39 ≤ P.s ∧ 2 ≤ omega P.s := by
    intro hk3_dvd
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, sB', _, y',
        _, _, _, _, _, _, _, _, _, hy'_pos,
        _, _, _, _, hsB'_sf, _, _,
        _, _, _, _, hB'_fac, _, _,
        _, _, _, _, _, _,
        _, hsB'_ge7, _, _, hs_ge39, _, _, hω_s, _, _, _, _⟩ :=
      alpha_mod_six_eq_five_three_factorization n P hα5 hk3_dvd
    have heq_sB : sB = sB' := by
      have h2eq : 2 * (sB * y ^ 2) = 2 * (sB' * y' ^ 2) := by
        calc
          2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
          _ = P.p ^ k + 1 := hB_fac.symm
          _ = 2 * sB' * y' ^ 2 := hB'_fac
          _ = 2 * (sB' * y' ^ 2) := by ring
      have heq_sq : sB * y ^ 2 = sB' * y' ^ 2 := by omega
      exact eq_of_squarefree_mul_sq_eq_lbf hsB_sf hsB'_sf hy_pos hy'_pos heq_sq
    exact ⟨heq_sB ▸ hsB'_ge7, hs_ge39, hω_s⟩
  have h3_ndvd_k_imp : ¬ (3 ∣ k) → ¬ (3 ∣ sA) ∧ 5 ≤ sA ∧ (P.p % 3 = 1 → ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s)) := by
    intro hk3_ndvd
    have hp_ndvd3 : ¬ (3 ∣ P.p) := fun h3p ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
      omega
    have hp3_cases : P.p % 3 = 1 ∨ P.p % 3 = 2 := by omega
    have hndvd3_A : ¬ (3 ∣ σ 1 (P.p ^ (k - 1))) := by
      have hk_sub : k - 1 + 1 = k := by omega
      rw [sigma_one_prime_pow P.hp_prime, hk_sub]
      rcases hp3_cases with hp3_1 | hp3_2
      · have hsum_mod3 : (∑ i ∈ Finset.range k, P.p ^ i) % 3 = k % 3 := by
          have hpow : ∀ i : ℕ, P.p ^ i % 3 = 1 := fun i ↦ by
            rw [Nat.pow_mod, hp3_1, one_pow]; decide
          have hgen : ∀ m : ℕ, (∑ i ∈ Finset.range m, P.p ^ i) % 3 = m % 3 := by
            intro m
            induction m with
            | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
            | succ m ih =>
              rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow m]
              have hm3 : m % 3 < 3 := Nat.mod_lt m (by decide)
              omega
          exact hgen k
        intro h3
        have h0 : (∑ i ∈ Finset.range k, P.p ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
        exact hk3_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
      · have hmod1 := sum_pow_mod_three_eq_one_lbf hp3_2 hk_odd
        intro h3
        have h0 : (∑ i ∈ Finset.range k, P.p ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
        exact absurd (hmod1.symm.trans h0) (by decide)
    have hndvd3_sA : ¬ (3 ∣ sA) := fun h3sA ↦ hndvd3_A (dvd_trans h3sA ⟨x ^ 2, hA_fac⟩)
    have hsA_ge5 : 5 ≤ sA := by
      have hsA_ne3 : sA ≠ 3 := fun h3 ↦ hndvd3_sA (h3 ▸ dvd_rfl)
      have := Nat.odd_iff.mp hsA_odd
      omega
    refine ⟨hndvd3_sA, hsA_ge5, fun hp3_1 ↦ ?_⟩
    have hpk_mod3 : P.p ^ k % 3 = 1 := by
      rw [pow_odd_mod_three_lbf hp_ndvd3 hk_odd, hp3_1]
    have hndvd3_pk1 : ¬ (3 ∣ P.p ^ k + 1) := fun h3 ↦ by
      have h0 : (P.p ^ k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      omega
    have hndvd3_sB : ¬ (3 ∣ sB) := fun h3sB ↦
      hndvd3_pk1 (dvd_trans h3sB ⟨2 * y ^ 2, by rw [hB_fac]; ring⟩)
    have hndvd3_s : ¬ (3 ∣ P.s) := by
      rw [hs_eq]
      intro h3s
      rcases Nat.prime_three.dvd_mul.mp h3s with h3A | h3B
      · exact hndvd3_sA h3A
      · exact hndvd3_sB h3B
    exact ⟨hndvd3_sB, hndvd3_s⟩
  exact ⟨hk_odd, hk3, hk_eq, hcop_AB, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hsA_sf, hsB_sf, hsA_odd, hsB_odd, hx_odd, hy_odd, hcop_sAB, hcop_xy, hs_eq, hv_eq,
    hA_fac, hB_fac, h4sAx2, hpk1_lt, hsBy2_lt, hpk_lt_2sBy2, hsA_ge3, hsA_ω1,
    hcop_sA_p1, hs_ndvd_p1, hsA_pf', hsB_pf, h3_dvd_k_imp, h3_ndvd_k_imp⟩

/-- **[Bloc 2 — Théorème 6 (100 % `ℕ`)]** Invariants complets modulo `4` et modulo `8` ainsi
qu'obstructions modulo `3` (et modulo `9` / `12` / `24` / `36`) sur toute factorisation en deux
moitiés `(sA, sB, x, y)` lorsque `5 ≤ P.α`. -/
theorem alpha_ge_five_mod_three_and_mod_eight_obstructions
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∀ sA sB x y : ℕ, 0 < sA → 0 < sB → 0 < x → 0 < y →
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 → P.s = sA * sB →
      (P.p % 4 = 1 ∧ P.α % 4 = 1 ∧ (P.p % 8 = 1 ∨ P.p % 8 = 5) ∧ (P.α % 8 = 1 ∨ P.α % 8 = 5)) ∧
      (n % 8 = P.p % 8 ∧ P.index % 4 = P.s % 4) ∧
      (sA % 4 = k % 4 ∧ sB % 4 = ((P.p + 1) / 2) % 4) ∧
      ((P.α % 8 = 1 ↔ k % 4 = 1) ∧ (P.α % 8 = 5 ↔ k % 4 = 3)) ∧
      ((P.p % 8 = 1 → sB % 4 = 1) ∧
        (P.p % 8 = 5 → sB % 4 = 3 ∧ 3 ≤ sB ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s)) ∧
      ((P.α % 8 = 1 → sA % 4 = 1 ∧ 5 ≤ sA) ∧ (P.α % 8 = 5 → sA % 4 = 3)) ∧
      (P.s % 4 = 1 ↔ (P.p % 8 = 1 ↔ P.α % 8 = 1)) ∧
      (P.s % 4 = 3 ↔ ((P.p % 8 = 1 ∧ P.α % 8 = 5) ∨ (P.p % 8 = 5 ∧ P.α % 8 = 1))) ∧
      (∀ q : ℕ, Odd q → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7) ∧ q ^ 2 % 8 = 1) ∧
      (P.p % 3 = 1 ∨ P.p % 3 = 2) ∧
      (P.p % 3 = 1 → ¬ (3 ∣ k) → ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ sA) ∧ ¬ (3 ∣ sB)) ∧
      (P.p % 3 = 1 → 3 ∣ k → 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9) ∧
      (P.p % 3 = 2 → ¬ (3 ∣ sA) ∧ ¬ (3 ∣ x) ∧ 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧
        (¬ (3 ∣ k) → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s)) ∧
      (¬ (3 ∣ n) → P.p % 12 = 1 ∧ n % 12 = 1 ∧ ¬ (3 ∣ k) ∧
        ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ sA) ∧ ¬ (3 ∣ sB) ∧
        (P.p % 8 = 1 ↔ n % 24 = 1) ∧ (P.p % 8 = 5 ↔ n % 24 = 13)) := by
  intro k sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hs_eq
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hp_ndvd3 : ¬ (3 ∣ P.p) := fun h3p ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
    omega
  have hp3_cases : P.p % 3 = 1 ∨ P.p % 3 = 2 := by omega
  have hsA_sf : Squarefree sA := P.hs_squarefree.squarefree_of_dvd ⟨sB, hs_eq⟩
  have hsB_sf : Squarefree sB := P.hs_squarefree.squarefree_of_dvd ⟨sA, by rw [hs_eq, mul_comm]⟩
  obtain ⟨_, _, _, _, hsA_mod4, hsB_mod4, hp8_1, hα8_1, hα8_5, _⟩ :=
    alpha_ge_five_half_factorization_mod_four_and_bounds n P hα5 sA sB x y
      hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac
  have heul := euler_s_index_mod_congruences n hodd hperf P
  have hmod48_basic : P.p % 4 = 1 ∧ P.α % 4 = 1 ∧
      (P.p % 8 = 1 ∨ P.p % 8 = 5) ∧ (P.α % 8 = 1 ∨ P.α % 8 = 5) :=
    ⟨P.hp4, P.hα4, by have := P.hp4; omega, by have := P.hα4; omega⟩
  have hn_ind : n % 8 = P.p % 8 ∧ P.index % 4 = P.s % 4 := ⟨heul.2.1, heul.2.2.1⟩
  have hk_mod4_iff : (P.α % 8 = 1 ↔ k % 4 = 1) ∧ (P.α % 8 = 5 ↔ k % 4 = 3) := by
    have := P.hα4
    constructor <;> constructor <;> intro h <;> omega
  have hp8_5_imp : P.p % 8 = 5 → sB % 4 = 3 ∧ 3 ≤ sB ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s := by
    intro hp8
    obtain ⟨_, _, _, sA', sB', x', y', _, hsB'_pos, _, hy'_pos, _, hsB'_sf, _, _, _, _,
        _, _, hA'_fac, hB'_fac, _, _, _, _, _, hmod8_5⟩ :=
      alpha_ge_five_s_half_factorization n P hα5
    have hsB_eq : sB = sB' := by
      have h2eq : 2 * (sB * y ^ 2) = 2 * (sB' * y' ^ 2) := by
        calc
          2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
          _ = P.p ^ k + 1 := hB_fac.symm
          _ = 2 * sB' * y' ^ 2 := hB'_fac
          _ = 2 * (sB' * y' ^ 2) := by ring
      exact eq_of_squarefree_mul_sq_eq_lbf hsB_sf hsB'_sf hy_pos hy'_pos (by omega)
    obtain ⟨hsB'_3, hsB'_mod4, hω_s, hs_15⟩ := hmod8_5 hp8
    rw [← hsB_eq] at hsB'_3 hsB'_mod4
    exact ⟨hsB'_mod4, hsB'_3, hω_s, hs_15⟩
  have hs_mod4_3_iff :
      P.s % 4 = 3 ↔ ((P.p % 8 = 1 ∧ P.α % 8 = 5) ∨ (P.p % 8 = 5 ∧ P.α % 8 = 1)) := by
    have hs_odd : Odd P.s := odd_of_dvd_odd_lbf hodd (by
      have hs_m : P.s ∣ P.m := ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hs_m (by decide)) _)
    have hs4_cases : P.s % 4 = 1 ∨ P.s % 4 = 3 := by
      have := Nat.odd_iff.mp hs_odd
      omega
    have hp8_c := hmod48_basic.2.2.1
    have hα8_c := hmod48_basic.2.2.2
    have h1 := heul.2.2.2.1
    constructor
    · intro hs3
      have hnot : ¬ (P.p % 8 = 1 ↔ P.α % 8 = 1) := fun hiff ↦ by
        have := h1.mpr hiff
        omega
      rcases hp8_c with hp1 | hp5 <;> rcases hα8_c with hα1 | hα5'
      · exact absurd ⟨fun _ ↦ hα1, fun _ ↦ hp1⟩ hnot
      · exact Or.inl ⟨hp1, hα5'⟩
      · exact Or.inr ⟨hp5, hα1⟩
      · exfalso
        exact hnot ⟨fun hp1 ↦ by omega, fun hα1 ↦ by omega⟩
    · intro hdisj
      have hnot : ¬ (P.p % 8 = 1 ↔ P.α % 8 = 1) := by
        rcases hdisj with ⟨hp1, hα5'⟩ | ⟨hp5, hα1⟩
        · intro hiff; have := hiff.mp hp1; omega
        · intro hiff; have := hiff.mpr hα1; omega
      have hne1 : P.s % 4 ≠ 1 := fun hs1 ↦ hnot (h1.mp hs1)
      omega
  have hodd_sq8 : ∀ q : ℕ, Odd q → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7) ∧ q ^ 2 % 8 = 1 := by
    intro q hq
    have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
      have := Nat.odd_iff.mp hq
      omega
    refine ⟨hq8, ?_⟩
    rw [sq, Nat.mul_mod]
    rcases hq8 with h | h | h | h <;> rw [h]
  have hσ_dvd_2n : σ 1 (P.p ^ P.α) ∣ 2 * n := by
    have hmul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
      rw [P.hsigma_p, P.hsigma_m]
      conv_rhs => rw [P.hn_eq]
      ring
    exact ⟨σ 1 (P.m ^ 2), hmul.symm⟩
  have hmod3_1_notk : P.p % 3 = 1 → ¬ (3 ∣ k) →
      ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ sA) ∧ ¬ (3 ∣ sB) := by
    intro hp3_1 hk3_ndvd
    have hndvd3_A : ¬ (3 ∣ σ 1 (P.p ^ (k - 1))) := by
      have hk_sub : k - 1 + 1 = k := by omega
      rw [sigma_one_prime_pow P.hp_prime, hk_sub]
      have hpow : ∀ i : ℕ, P.p ^ i % 3 = 1 := fun i ↦ by
        rw [Nat.pow_mod, hp3_1, one_pow]; decide
      have hgen : ∀ m : ℕ, (∑ i ∈ Finset.range m, P.p ^ i) % 3 = m % 3 := by
        intro m
        induction m with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow m]
          have hm3 : m % 3 < 3 := Nat.mod_lt m (by decide)
          omega
      intro h3
      have h0 : (∑ i ∈ Finset.range k, P.p ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      have hkm := hgen k
      exact hk3_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hndvd3_sA : ¬ (3 ∣ sA) := fun h3sA ↦ hndvd3_A (dvd_trans h3sA ⟨x ^ 2, hA_fac⟩)
    have hpk_mod3 : P.p ^ k % 3 = 1 := by
      rw [pow_odd_mod_three_lbf hp_ndvd3 hk_odd, hp3_1]
    have hndvd3_pk1 : ¬ (3 ∣ P.p ^ k + 1) := fun h3 ↦ by
      have h0 : (P.p ^ k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      omega
    have hndvd3_sB : ¬ (3 ∣ sB) := fun h3sB ↦
      hndvd3_pk1 (dvd_trans h3sB ⟨2 * y ^ 2, by rw [hB_fac]; ring⟩)
    have hndvd3_s : ¬ (3 ∣ P.s) := by
      rw [hs_eq]
      intro h3s
      rcases Nat.prime_three.dvd_mul.mp h3s with h3A | h3B
      · exact hndvd3_sA h3A
      · exact hndvd3_sB h3B
    have hndvd3_v : ¬ (3 ∣ P.v) := by
      intro h3v
      have h3_2sv2 : 3 ∣ 2 * P.s * P.v ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow h3v (by decide)) _
      have hα_2k : P.α = 2 * k - 1 := by omega
      have hfac : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
        rw [← P.hsigma_p, hα_2k]
        exact sigma_one_prime_pow_factor_half_lbf P.hp_prime (by omega)
      rw [hfac] at h3_2sv2
      rcases Nat.prime_three.dvd_mul.mp h3_2sv2 with h3A | h3B
      · exact hndvd3_A h3A
      · exact hndvd3_pk1 h3B
    exact ⟨hndvd3_s, hndvd3_v, hndvd3_sA, hndvd3_sB⟩
  have hmod3_1_k : P.p % 3 = 1 → 3 ∣ k → 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 := by
    intro _ hk3_dvd
    have hsyl := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3_dvd
    exact ⟨hsyl.1, hsyl.2.1, hsyl.2.2.1⟩
  have hmod3_2 : P.p % 3 = 2 →
      ¬ (3 ∣ sA) ∧ ¬ (3 ∣ x) ∧ 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧
      (¬ (3 ∣ k) → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s) := by
    intro hp3_2
    have hndvd3_A : ¬ (3 ∣ σ 1 (P.p ^ (k - 1))) := by
      have hk_sub : k - 1 + 1 = k := by omega
      rw [sigma_one_prime_pow P.hp_prime, hk_sub]
      have hmod1 := sum_pow_mod_three_eq_one_lbf hp3_2 hk_odd
      intro h3
      have h0 : (∑ i ∈ Finset.range k, P.p ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      exact absurd (hmod1.symm.trans h0) (by decide)
    have hndvd3_sA : ¬ (3 ∣ sA) := fun h3sA ↦ hndvd3_A (dvd_trans h3sA ⟨x ^ 2, hA_fac⟩)
    have hndvd3_x : ¬ (3 ∣ x) := fun h3x ↦ by
      have h3x2 : 3 ∣ x ^ 2 := dvd_pow h3x (by decide : 2 ≠ 0)
      exact hndvd3_A (dvd_trans h3x2 ⟨sA, by rw [hA_fac, mul_comm]⟩)
    have h3_p1 : 3 ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hp1_dvd_σ : P.p + 1 ∣ σ 1 (P.p ^ P.α) := by
      have hα_2k : P.α = 2 * k - 1 := by omega
      rw [hα_2k, sigma_one_prime_pow_factor_half_lbf P.hp_prime (by omega)]
      exact dvd_mul_of_dvd_right (add_one_dvd_pow_add_one_of_odd_lbf hk_odd) _
    have h3_2sv2 : 3 ∣ 2 * P.s * P.v ^ 2 := by
      rw [← P.hsigma_p]
      exact dvd_trans h3_p1 hp1_dvd_σ
    have h3_sv2 : 3 ∣ P.s * P.v ^ 2 :=
      (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
        (by rwa [show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring] at h3_2sv2)
    have h3_m : 3 ∣ P.m := by
      rcases Nat.prime_three.dvd_mul.mp h3_sv2 with h3s | h3v2
      · exact dvd_trans h3s ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
      · exact dvd_trans (Nat.prime_three.dvd_of_dvd_pow h3v2)
          ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
    have h3_n : 3 ∣ n := by
      rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_trans h3_m (dvd_pow_self P.m (by decide))) _
    have hn36 : n % 36 = 9 := (roberts_touchard_congruence_refinement n hodd hperf P).2.2 h3_n |>.1
    have hnot3k_imp : ¬ (3 ∣ k) → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s := by
      intro hk3_ndvd hp9
      have hnot9 : ¬ (9 ∣ P.p ^ k + 1) :=
        mod_nine_pow_odd_not_three_dvd_lbf hp3_2 hp9 hk_odd hk3_ndvd
      have h3_pk1 : 3 ∣ P.p ^ k + 1 :=
        dvd_trans h3_p1 (add_one_dvd_pow_add_one_of_odd_lbf hk_odd)
      rw [hB_fac] at h3_pk1 hnot9
      have h3_sBy2 : 3 ∣ sB * y ^ 2 :=
        (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
          (by rwa [show 2 * sB * y ^ 2 = 2 * (sB * y ^ 2) by ring] at h3_pk1)
      have hndvd3_y : ¬ (3 ∣ y) := fun h3y ↦ by
        have h9y2 : 9 ∣ y ^ 2 := by simpa only [sq] using Nat.mul_dvd_mul h3y h3y
        exact hnot9 (dvd_mul_of_dvd_right h9y2 (2 * sB))
      have h3_sB : 3 ∣ sB := by
        rcases Nat.prime_three.dvd_mul.mp h3_sBy2 with h3sB | h3y2
        · exact h3sB
        · exact absurd (Nat.prime_three.dvd_of_dvd_pow h3y2) hndvd3_y
      exact ⟨h3_sB, hs_eq ▸ dvd_mul_of_dvd_right h3_sB sA⟩
    exact ⟨hndvd3_sA, hndvd3_x, h3_m, h3_n, hn36, hnot3k_imp⟩
  have hnot3n : ¬ (3 ∣ n) → P.p % 12 = 1 ∧ n % 12 = 1 ∧ ¬ (3 ∣ k) ∧
      ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ sA) ∧ ¬ (3 ∣ sB) ∧
      (P.p % 8 = 1 ↔ n % 24 = 1) ∧ (P.p % 8 = 5 ↔ n % 24 = 13) := by
    intro h3n
    obtain ⟨hp12, hn12, h24_1, h24_5⟩ := (roberts_touchard_congruence_refinement n hodd hperf P).2.1 h3n
    have hp3_1 : P.p % 3 = 1 := by omega
    have hk3_ndvd : ¬ (3 ∣ k) := fun hk3 ↦ h3n (hmod3_1_k hp3_1 hk3).2.1
    obtain ⟨hns, hnv, hnsA, hnsB⟩ := hmod3_1_notk hp3_1 hk3_ndvd
    exact ⟨hp12, hn12, hk3_ndvd, hns, hnv, hnsA, hnsB, h24_1.symm, h24_5.symm⟩
  exact ⟨hmod48_basic, hn_ind, ⟨hsA_mod4, hsB_mod4⟩, hk_mod4_iff,
    ⟨hp8_1, hp8_5_imp⟩, ⟨fun h ↦ ⟨(hα8_1 h).2.1, (hα8_1 h).2.2 hsA_sf⟩, fun h ↦ (hα8_5 h).2⟩,
    heul.2.2.2.1, hs_mod4_3_iff, hodd_sq8, hp3_cases, hmod3_1_notk, hmod3_1_k, hmod3_2, hnot3n⟩

/-- **[Bloc 2 — Théorème 7 (100 % `ℕ`)]** Structure complète de l'indice `P.index`, des
fonctions `omega` et `bigOmega`, borne `6125 * (radical n) ^ 2 ≤ n`, branches `(P.p % 8 = 5 ∨ 3 ∣ k)`,
`3 ∣ k` et couplage `¬ (3 ∣ n)` avec Sylvester/Norton/Brauer (`8 ≤ omega n`, `2 * omega n + 7 ≤ bigOmega n`,
`23 ≤ bigOmega n`, `37 ≤ bigOmega n`, `61 ≤ bigOmega n`). -/
theorem alpha_ge_five_index_and_omega_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    15 ≤ P.index ∧ P.s ∣ P.index ∧ P.s ∣ radical P.index ∧ P.s ≤ radical P.index ∧
    radical P.index ≤ P.index ∧
    1 ≤ omega P.s ∧ omega P.s ≤ omega P.index ∧ omega P.index ≤ omega P.m ∧
    omega P.m + 1 = omega n ∧ 5 ≤ omega n ∧
    6125 * (radical n) ^ 2 ≤ n ∧ 2 * omega n + 5 ≤ bigOmega n ∧ 15 ≤ bigOmega n ∧
    ((P.p % 8 = 5 ∨ 3 ∣ (P.α + 1) / 2) →
      2 ≤ omega P.s ∧ 2 ≤ omega P.index ∧ 15 ≤ P.s ∧ 15 ≤ radical P.index) ∧
    (3 ∣ (P.α + 1) / 2 →
      39 ≤ P.s ∧ 39 ≤ radical P.index ∧ 39 ≤ P.index ∧
      2 ≤ omega P.s ∧ 2 ≤ omega P.index ∧
      3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧ P.p ≠ 5 ∧ 13 ≤ P.p ∧
      (P.p % 3 = 2 → 91 ≤ P.s ∧ 91 ≤ radical P.index) ∧
      (5 ∣ n → P.p % 7 = 1 ∧ ¬ (7 ∣ n) ∧ 9 * radical P.m ≤ P.m)) ∧
    (¬ (3 ∣ n) →
      ¬ (3 ∣ (P.α + 1) / 2) ∧ 8 ≤ omega n ∧ 7 ≤ omega P.m ∧
      2 * omega n + 7 ≤ bigOmega n ∧ 23 ≤ bigOmega n ∧
      (¬ (5 ∣ n) → 15 ≤ omega n ∧ 37 ≤ bigOmega n) ∧
      (¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n ∧ 61 ≤ bigOmega n)) := by
  have hd_pos : 0 < P.index := index_pos_lbf P
  have hm_pos : 0 < P.m := m_pos_lbf P
  have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
  have hstruct := alpha_ge_five_s_arith_structure n hodd hperf P hα5
  have hs_ω1 : 1 ≤ omega P.s := hstruct.2.2.2.2.1
  have hs_dvd_d : P.s ∣ P.index := hstruct.2.2.2.2.2.2.2.2.1
  have hs_dvd_rad_d : P.s ∣ radical P.index := hstruct.2.2.2.2.2.2.2.2.2.2.1
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
  have hs_le_rad_d : P.s ≤ radical P.index := Nat.le_of_dvd hrad_d_pos hs_dvd_rad_d
  have hrad_d_le_d : radical P.index ≤ P.index :=
    Nat.le_of_dvd hd_pos (radical_dvd_self hd_pos.ne').1
  have hω_s_d : omega P.s ≤ omega P.index := by
    have hsub : P.s.primeFactors ⊆ P.index.primeFactors := fun q hq ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_d, hd_pos.ne'⟩
    exact Finset.card_le_card hsub
  have hω_d_m : omega P.index ≤ omega P.m := by
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      refine ⟨P.s * P.v ^ 2, ?_⟩
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      ring
    have hsub : P.index.primeFactors ⊆ P.m.primeFactors := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans hqd hd_dvd_m2)
      exact Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm_pos.ne'⟩
    exact Finset.card_le_card hsub
  have hω_eq : omega P.m + 1 = omega n := (omega_and_radical_eq_of_params n P).2.2.1.symm
  have hω_5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have h6125 : 6125 * (radical n) ^ 2 ≤ n :=
    (small_euler_power_parametric_radical_bound n hodd hperf P).2.2.2 hα5
  have hΩ_lb := (odd_perfect_bigOmega_lower_bounds n hodd hperf P).2.2.1 hα5
  have hbranch_8_or_3 : (P.p % 8 = 5 ∨ 3 ∣ (P.α + 1) / 2) →
      2 ≤ omega P.s ∧ 2 ≤ omega P.index ∧ 15 ≤ P.s ∧ 15 ≤ radical P.index := by
    intro hdisj
    have h2s : 2 ≤ omega P.s ∧ 15 ≤ P.s := by
      rcases hdisj with hp8 | hk3
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, hmod8⟩ := alpha_ge_five_s_half_factorization n P hα5
        exact ⟨(hmod8 hp8).2.2.1, (hmod8 hp8).2.2.2⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _,
            _, _, _, _, _, _, _,
            _, _,
            _, _, _, _,
            _, _, _, _, hs39, _, _, hωs, _, _, _, _⟩ :=
          alpha_mod_six_eq_five_three_factorization n P hα5 hk3
        exact ⟨hωs, by omega⟩
    exact ⟨h2s.1, le_trans h2s.1 hω_s_d, h2s.2, le_trans h2s.2 hs_le_rad_d⟩
  have hbranch_k3 : 3 ∣ (P.α + 1) / 2 →
      39 ≤ P.s ∧ 39 ≤ radical P.index ∧ 39 ≤ P.index ∧
      2 ≤ omega P.s ∧ 2 ≤ omega P.index ∧
      3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧ P.p ≠ 5 ∧ 13 ≤ P.p ∧
      (P.p % 3 = 2 → 91 ≤ P.s ∧ 91 ≤ radical P.index) ∧
      (5 ∣ n → P.p % 7 = 1 ∧ ¬ (7 ∣ n) ∧ 9 * radical P.m ≤ P.m) := by
    intro hk3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _,
        _, _, _, _, _, _, _,
        _, _,
        _, _, _, _,
        _, _, _, _, hs39, _, _, hωs, hd39, hωd, _, hbr2⟩ :=
      alpha_mod_six_eq_five_three_factorization n P hα5 hk3
    have hsyl := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
    refine ⟨hs39, le_trans hs39 hs_le_rad_d, hd39, hωs, hωd,
      hsyl.1, hsyl.2.1, hsyl.2.2.1, hsyl.2.2.2.1, hsyl.2.2.2.2.1,
      fun hp3_2 ↦ ?_, hsyl.2.2.2.2.2.2.1⟩
    have h91 := (hbr2 hp3_2).2.2.2.2.2
    exact ⟨h91, le_trans h91 hs_le_rad_d⟩
  have hbranch_not3 : ¬ (3 ∣ n) →
      ¬ (3 ∣ (P.α + 1) / 2) ∧ 8 ≤ omega n ∧ 7 ≤ omega P.m ∧
      2 * omega n + 7 ≤ bigOmega n ∧ 23 ≤ bigOmega n ∧
      (¬ (5 ∣ n) → 15 ≤ omega n ∧ 37 ≤ bigOmega n) ∧
      (¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n ∧ 61 ≤ bigOmega n) := by
    intro h3n
    have hk3_ndvd : ¬ (3 ∣ (P.α + 1) / 2) := fun hk3 ↦ h3n (hbranch_k3 hk3).2.2.2.2.2.2.1
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf h3n
    have hωm7 : 7 ≤ omega P.m := by omega
    obtain ⟨hid, _, hk2⟩ := odd_perfect_bigOmega_identity n hodd hperf P
    have hno : ¬ ∃ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = 2 ∧
        ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1 := by
      rintro ⟨q₀, hq₀_mem, hq₀_e, hrest⟩
      exact h3n (brauer_three_dvd n hodd hperf P hq₀_mem hq₀_e hrest)
    have hbig2 : 2 ≤ bigOmega (P.m / radical P.m) := hk2 hno
    have hΩ_23 : 2 * omega n + 7 ≤ bigOmega n := by omega
    refine ⟨hk3_ndvd, hω8, hωm7, hΩ_23, by omega, fun h5n ↦ ?_, fun h5n h7n ↦ ?_⟩
    · have hω15 : 15 ≤ omega n := fifteen_le_omega_of_not_three_five_dvd n hodd hperf h3n h5n
      exact ⟨hω15, by omega⟩
    · have hω27 : 27 ≤ omega n :=
        twentyseven_le_omega_of_not_three_five_seven_dvd n hodd hperf h3n h5n h7n
      exact ⟨hω27, by omega⟩
  exact ⟨hd15, hs_dvd_d, hs_dvd_rad_d, hs_le_rad_d, hrad_d_le_d, hs_ω1, hω_s_d, hω_d_m,
    hω_eq, hω_5, h6125, hΩ_lb.1, hΩ_lb.2, hbranch_8_or_3, hbranch_k3, hbranch_not3⟩

/-! ### Bloc 3 — `halfBBakerOmega`, bornes *abc* & Baker, finitude, anti-`IMP-12` et filtre anti-*spoof* -/

/-- Nombre de facteurs premiers distincts du produit du triplet *abc* demi-équation
`1 + p ^ k = 2 * sB * y ^ 2` : `ω(1 * p ^ k * (2 * sB * y ^ 2))`. -/
@[expose] def halfBBakerOmega (p k sB y : ℕ) : ℕ :=
  omega (1 * p ^ k * (2 * sB * y ^ 2))

private theorem squarefree_dvd_and_sq_dvd_of_mul_sq_eq_lbf {s A y z : ℕ}
    (hs : Squarefree s) (hs_pos : 0 < s) (hA_pos : 0 < A) (hy_pos : 0 < y) (hz_pos : 0 < z)
    (heq : s * y ^ 2 = A * z ^ 2) :
    s ∣ A ∧ z ∣ y := by
  have hs_dvd_A : s ∣ A := by
    rw [← Nat.factorization_le_iff_dvd hs_pos.ne' hA_pos.ne']
    intro q
    by_cases hq : q.Prime
    · have hsf : s.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbf hs hq
      have hL : (s * y ^ 2).factorization q = s.factorization q + 2 * y.factorization q := by
        rw [Nat.factorization_mul hs_pos.ne' (pow_ne_zero 2 hy_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (A * z ^ 2).factorization q = A.factorization q + 2 * z.factorization q := by
        rw [Nat.factorization_mul hA_pos.ne' (pow_ne_zero 2 hz_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hq_eq : (s * y ^ 2).factorization q = (A * z ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s hq]
      exact Nat.zero_le _
  obtain ⟨C, hC⟩ := hs_dvd_A
  have hyz_sq : y ^ 2 = C * z ^ 2 := by
    have hmul : s * y ^ 2 = s * (C * z ^ 2) := by
      rw [heq, hC, mul_assoc]
    exact Nat.mul_left_cancel hs_pos hmul
  have hz_dvd_y : z ∣ y := by
    rw [← Nat.factorization_le_iff_dvd hz_pos.ne' hy_pos.ne']
    intro q
    have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hyz_sq
      exact (pow_pos hy_pos 2).ne' hyz_sq
    have hL : (y ^ 2).factorization q = 2 * y.factorization q := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hR : (C * z ^ 2).factorization q = C.factorization q + 2 * z.factorization q := by
      rw [Nat.factorization_mul hC_pos.ne' (pow_ne_zero 2 hz_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_eq : (y ^ 2).factorization q = (C * z ^ 2).factorization q := by rw [hyz_sq]
    omega
  exact ⟨⟨C, hC⟩, hz_dvd_y⟩

private theorem half_b_pow_five_k_sub_fourteen_abc_lbf {K : ℝ → ℝ}
    (hABC : EffectiveABCConjectureStmt K) {n k sB y : ℕ} (P : OddPerfectParams n)
    (hk3 : 3 ≤ k) (hsB_pos : 0 < sB) (hy_pos : 0 < y)
    (hB_eq : P.p ^ k + 1 = 2 * sB * y ^ 2) :
    (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
    (P.p : ℝ) ^ (9 * k - 22) < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 := by
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  set R_B : ℕ := 2 * P.p * sB * y
  have hRB_pos : 0 < R_B :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
  have hrad_le : radical (1 * P.p ^ k * (2 * sB * y ^ 2)) ≤ R_B := by
    refine radical_le_of_primeFactors_dvd hRB_pos fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 1 * P.p ^ k * (2 * sB * y ^ 2) := Nat.dvd_of_mem_primeFactors hq
    rw [one_mul] at hq_dvd
    rcases hq_prime.dvd_mul.mp hq_dvd with hpk | hright
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hpk) 2) sB) y
    · rcases hq_prime.dvd_mul.mp hright with h2sB | hy2
      · rcases hq_prime.dvd_mul.mp h2sB with h2 | hsB
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 P.p) sB) y
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsB (2 * P.p)) y
      · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hy2) _
  have hpk_ge3 : 3 ≤ P.p ^ k := by
    calc
      3 ≤ P.p := by omega
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  have hRB_sq_lt : R_B ^ 2 < 3 * P.p ^ (k + 2) * sB := by
    have h2pk1 : 2 * (P.p ^ k + 1) < 3 * P.p ^ k := by omega
    have hfac_pos : 0 < P.p ^ 2 * sB := Nat.mul_pos (pow_pos P.hp_prime.pos 2) hsB_pos
    have hpow : P.p ^ 2 * P.p ^ k = P.p ^ (k + 2) := by rw [← pow_add]; congr 1; omega
    calc
      R_B ^ 2 = (P.p ^ 2 * sB) * (2 * (2 * sB * y ^ 2)) := by dsimp only [R_B]; ring
      _ = (P.p ^ 2 * sB) * (2 * (P.p ^ k + 1)) := by rw [← hB_eq]
      _ < (P.p ^ 2 * sB) * (3 * P.p ^ k) := Nat.mul_lt_mul_of_pos_left h2pk1 hfac_pos
      _ = 3 * (P.p ^ 2 * P.p ^ k) * sB := by ring
      _ = 3 * P.p ^ (k + 2) * sB := by rw [hpow]
  have hparam : ∀ ε : ℝ, 0 < ε →
      (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) <
        K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
    have heq_abc : 1 + P.p ^ k = 2 * sB * y ^ 2 := by omega
    have habc := hABC_ineq 1 (P.p ^ k) (2 * sB * y ^ 2) Nat.zero_lt_one
      (pow_pos P.hp_prime.pos k) heq_abc (Nat.coprime_one_left _)
    have hstep : ((2 * sB * y ^ 2 : ℕ) : ℝ) < K ε * (R_B : ℝ) ^ (1 + ε) := by
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le)
        (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
    have hpk_lt : (P.p : ℝ) ^ k < K ε * (R_B : ℝ) ^ (1 + ε) := by
      have h1 : (P.p : ℝ) ^ k < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
        have hnat : P.p ^ k < 2 * sB * y ^ 2 := by omega
        have hcast : ((P.p ^ k : ℕ) : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow] at hcast
      exact lt_trans h1 hstep
    have hsq := pow_lt_pow_left₀ hpk_lt (by positivity) (by decide : 2 ≠ 0)
    have hL2 : ((P.p : ℝ) ^ k) ^ 2 = (P.p : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hR2 : ((R_B : ℝ) ^ (1 + ε)) ^ (2 : ℕ) = ((R_B : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_natCast ((R_B : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (Nat.cast_nonneg R_B),
        ← Real.rpow_natCast (R_B : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg R_B), mul_comm (1 + ε)]
    rw [hL2, mul_pow, hR2] at hsq
    have hRB2_r : (R_B : ℝ) ^ 2 < 3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ) := by
      have hcast : ((R_B ^ 2 : ℕ) : ℝ) < ((3 * P.p ^ (k + 2) * sB : ℕ) : ℝ) := by
        exact_mod_cast hRB_sq_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hRB2_rpow :
        ((R_B : ℝ) ^ 2) ^ (1 + ε) <
          (3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) * (sB : ℝ) ^ (1 + ε) := by
      have hlt := Real.rpow_lt_rpow (sq_nonneg _) hRB2_r (by linarith : (0 : ℝ) < 1 + ε)
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg sB),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (P.p : ℝ) (k + 2), ← Real.rpow_mul hp_rpos.le] at hlt
      exact hlt
    have hsplit : (P.p : ℝ) ^ (2 * k) =
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
          (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast (P.p : ℝ) (2 * k), ← Real.rpow_add hp_rpos]
      congr 1
      push_cast
      ring
    have hcomb :
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
            (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) <
          (K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) *
            (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by
      calc
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
            (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε))
          = (P.p : ℝ) ^ (2 * k) := hsplit.symm
        _ < K ε ^ 2 * ((R_B : ℝ) ^ 2) ^ (1 + ε) := hsq
        _ < K ε ^ 2 * ((3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) *
              (sB : ℝ) ^ (1 + ε)) := mul_lt_mul_of_pos_left hRB2_rpow (pow_pos hK_pos 2)
        _ = (K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) *
              (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
    exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hp_rpos _).le
  have hp6 : (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
    have h1 := hparam (1 / 6) (by norm_num)
    have hpow6 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 6 ≠ 0)
    have hL6 : ((P.p : ℝ) ^ ((1 - (1 / 6 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 6 : ℝ)))) ^ (6 : ℕ) =
        (P.p : ℝ) ^ (5 * k - 14) := by
      rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 6, ← Real.rpow_mul hp_rpos.le]
      have hexp : ((1 - (1 / 6 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 6 : ℝ))) * (6 : ℕ) =
          ((5 * k - 14 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 14 ≤ 5 * k)]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    have hR6 :
        (K (1 / 6) ^ 2 * (3 : ℝ) ^ (1 + (1 / 6 : ℝ)) * (sB : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (6 : ℕ) =
          2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((3 : ℝ) ^ _) 6,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((sB : ℝ) ^ _) 6,
        ← Real.rpow_mul (Nat.cast_nonneg sB)]
      have h7 : (1 + (1 / 6 : ℝ)) * (6 : ℕ) = (7 : ℕ) := by norm_num
      rw [h7, Real.rpow_natCast, Real.rpow_natCast]
      have h37 : (3 : ℝ) ^ 7 = 2187 := by norm_num
      rw [h37]
      ring
    rwa [hL6, hR6] at hpow6
  have hp10 : (P.p : ℝ) ^ (9 * k - 22) < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 := by
    have h1 := hparam (1 / 10) (by norm_num)
    have hpow10 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 10 ≠ 0)
    have hL10 :
        ((P.p : ℝ) ^ ((1 - (1 / 10 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 10 : ℝ)))) ^ (10 : ℕ) =
          (P.p : ℝ) ^ (9 * k - 22) := by
      rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 10, ← Real.rpow_mul hp_rpos.le]
      have hexp : ((1 - (1 / 10 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 10 : ℝ))) * (10 : ℕ) =
          ((9 * k - 22 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 22 ≤ 9 * k)]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    have hR10 :
        (K (1 / 10) ^ 2 * (3 : ℝ) ^ (1 + (1 / 10 : ℝ)) * (sB : ℝ) ^ (1 + (1 / 10 : ℝ))) ^ (10 : ℕ) =
          177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((3 : ℝ) ^ _) 10,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((sB : ℝ) ^ _) 10,
        ← Real.rpow_mul (Nat.cast_nonneg sB)]
      have h11 : (1 + (1 / 10 : ℝ)) * (10 : ℕ) = (11 : ℕ) := by norm_num
      rw [h11, Real.rpow_natCast, Real.rpow_natCast]
      have h311 : (3 : ℝ) ^ 11 = 177147 := by norm_num
      rw [h311]
      ring
    rwa [hL10, hR10] at hpow10
  exact ⟨hp6, hp10⟩

/-- **[Bloc 3 — Théorème 8]** Bornes *abc* effectives resserrées sur la 3-factorisation exacte
pour `P.α = 5` (incluant `P.p ^ 5 < 177147 * K (1 / 10) ^ 20 * sB ^ 11`, majorations sur
`y₀, z₁, y, P.v, n`, et majorations améliorées lorsque `P.m < P.p ^ 5`). -/
theorem alpha_five_effective_abc_tight_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) :
    ∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
      0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
      P.s = s₂ * sB ∧ P.v = z₂ * y ∧ sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
      13 ≤ s₁ ∧ 3 ≤ s₂ ∧ 7 ≤ sB ∧ 39 ≤ P.s ∧
      128 * (P.p : ℝ) ^ 9 < K (1 / 6) ^ 12 * ((s₂ * sB : ℕ) : ℝ) ^ 7 ∧
      128 ^ 5 * ((P.p ^ 5 : ℕ) : ℝ) ^ 9 < K (1 / 6) ^ 60 * ((s₂ * sB : ℕ) : ℝ) ^ 35 ∧
      (P.p : ℝ) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
      (P.p : ℝ) ^ 5 < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 ∧
      ((y₀ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 ∧ (z₁ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 ∧
        (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 10) ∧
      (16 * (P.v : ℝ) ^ 4 < (max (K (1 / 24)) 1) ^ 4 * (P.p : ℝ) ^ 5 ∧
        128 ^ 5 * (P.v : ℝ) ^ 18 < K (1 / 6) ^ 60 * ((s₂ * sB : ℕ) : ℝ) ^ 26) ∧
      ((n : ℝ) < (P.index : ℝ) * 177147 ^ 2 * K (1 / 10) ^ 40 * (sB : ℝ) ^ 22 ∧
        128 ^ 10 * (n : ℝ) ^ 9 < K (1 / 6) ^ 120 * (P.index : ℝ) ^ 9 * ((s₂ * sB : ℕ) : ℝ) ^ 70) ∧
      (P.m < P.p ^ 5 →
        (P.m : ℝ) < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 ∧
        (n : ℝ) < 177147 ^ 3 * K (1 / 10) ^ 60 * (sB : ℝ) ^ 33) := by
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, _, _, _, hB_eq, hsBy2, hPs, hPv,
      hs₁_ge13, hs₂_ge3, _, _, _, _, hsB_ge7, hs_ge39, _, _, _, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  have hK10_pos : 0 < K (1 / 10) := (hABC (1 / 10) (by norm_num)).1
  have habc_e := alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P (by omega)
  have hb_p9 : 128 * (P.p : ℝ) ^ 9 < K (1 / 6) ^ 12 * ((s₂ * sB : ℕ) : ℝ) ^ 7 := by
    simpa only [← hPs] using habc_e.2.1
  have hb_p5 : 128 ^ 5 * ((P.p ^ 5 : ℕ) : ℝ) ^ 9 < K (1 / 6) ^ 60 * ((s₂ * sB : ℕ) : ℝ) ^ 35 := by
    simpa only [← hPs, ← hα5] using habc_e.2.2.2.1
  have hk_eq : (P.α + 1) / 2 = 3 := by omega
  have hhalf_k3 := half_b_pow_five_k_sub_fourteen_abc_lbf hABC P (by decide : 3 ≤ 3)
    hsB_pos hy_pos hB_eq
  have hb_p1 : (P.p : ℝ) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
    simpa only [show 5 * 3 - 14 = 1 by decide, pow_one] using hhalf_k3.1
  have hb_p5_sB : (P.p : ℝ) ^ 5 < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 := by
    simpa only [show 9 * 3 - 22 = 5 by decide] using hhalf_k3.2
  have hs01_pos : 0 < s₀ * s₁ := Nat.mul_pos hs₀_pos hs₁_pos
  have hy0z1_pos : 0 < y₀ * z₁ := Nat.mul_pos hy₀_pos hz₁_pos
  have hdvd_y : y₀ * z₁ ∣ y :=
    (squarefree_dvd_and_sq_dvd_of_mul_sq_eq_lbf hsB_sf hsB_pos hs01_pos hy_pos hy0z1_pos hsBy2).2
  have hy₀_le : (y₀ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 := by
    have hle : y₀ ≤ y := Nat.le_of_dvd hy_pos (dvd_trans ⟨z₁, rfl⟩ hdvd_y)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 7
  have hz₁_le : (z₁ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 := by
    have hle : z₁ ≤ y := Nat.le_of_dvd hy_pos (dvd_trans ⟨y₀, by ring⟩ hdvd_y)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 7
  have hy7 : (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 10 := by
    have hB_eq' : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 := by rwa [hk_eq]
    have h := ((alpha_ge_five_half_equations_abc_bounds K hABC n P (by omega)).1 sB y
      hsB_pos hy_pos hB_eq').2.1
    rwa [hk_eq] at h
  have hv4 : 16 * (P.v : ℝ) ^ 4 < (max (K (1 / 24)) 1) ^ 4 * (P.p : ℝ) ^ 5 := by
    have h := ((alpha_ge_five_universal_v_and_excess_abc_bounds K hABC n hodd hperf P).2.1
      (by omega)).2.2.2.2
    simpa only [hα5, Nat.cast_pow] using h
  have hv18 : 128 ^ 5 * (P.v : ℝ) ^ 18 < K (1 / 6) ^ 60 * ((s₂ * sB : ℕ) : ℝ) ^ 26 := by
    simpa only [← hPs] using habc_e.2.2.2.2.1
  have hn_sB : (n : ℝ) < (P.index : ℝ) * 177147 ^ 2 * K (1 / 10) ^ 40 * (sB : ℝ) ^ 22 := by
    have hn_lt := (alpha_ge_five_s_arith_structure n hodd hperf P (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn_r : (n : ℝ) < (P.index : ℝ) * ((P.p : ℝ) ^ 5) ^ 2 := by
      have hcast : (n : ℝ) < ((P.index * (P.p ^ P.α) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn_lt
      simpa only [hα5, Nat.cast_mul, Nat.cast_pow] using hcast
    have hp10_lt := pow_lt_pow_left₀ hb_p5_sB (by positivity) (by decide : 2 ≠ 0)
    have hR2 : (177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11) ^ 2 =
        177147 ^ 2 * K (1 / 10) ^ 40 * (sB : ℝ) ^ 22 := by ring
    rw [hR2] at hp10_lt
    have hd_rpos : (0 : ℝ) < (P.index : ℝ) := Nat.cast_pos.mpr (index_pos_lbf P)
    calc
      (n : ℝ) < (P.index : ℝ) * ((P.p : ℝ) ^ 5) ^ 2 := hn_r
      _ < (P.index : ℝ) * (177147 ^ 2 * K (1 / 10) ^ 40 * (sB : ℝ) ^ 22) :=
          mul_lt_mul_of_pos_left hp10_lt hd_rpos
      _ = (P.index : ℝ) * 177147 ^ 2 * K (1 / 10) ^ 40 * (sB : ℝ) ^ 22 := by ring
  have hn9_sB :
      128 ^ 10 * (n : ℝ) ^ 9 < K (1 / 6) ^ 120 * (P.index : ℝ) ^ 9 * ((s₂ * sB : ℕ) : ℝ) ^ 70 := by
    simpa only [← hPs] using habc_e.2.2.2.2.2.2.2.2.1
  have hm_lt_imp : P.m < P.p ^ 5 →
      (P.m : ℝ) < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 ∧
      (n : ℝ) < 177147 ^ 3 * K (1 / 10) ^ 60 * (sB : ℝ) ^ 33 := by
    intro hm_lt
    have hm_r : (P.m : ℝ) < (P.p : ℝ) ^ 5 := by exact_mod_cast hm_lt
    have hm_b : (P.m : ℝ) < 177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11 := lt_trans hm_r hb_p5_sB
    have hn_nat : n < (P.p ^ 5) ^ 3 := by
      have hsq : P.m ^ 2 < (P.p ^ 5) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide : 2 ≠ 0)
      calc
        n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos 5)
        _ = (P.p ^ 5) ^ 3 := by ring
    have hn_r : (n : ℝ) < ((P.p : ℝ) ^ 5) ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ 5) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_nat
      simpa only [Nat.cast_pow] using hcast
    have hp15_lt := pow_lt_pow_left₀ hb_p5_sB (by positivity) (by decide : 3 ≠ 0)
    have hR3 : (177147 * K (1 / 10) ^ 20 * (sB : ℝ) ^ 11) ^ 3 =
        177147 ^ 3 * K (1 / 10) ^ 60 * (sB : ℝ) ^ 33 := by ring
    rw [hR3] at hp15_lt
    exact ⟨hm_b, lt_trans hn_r hp15_lt⟩
  exact ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
    hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
    hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hPs, hPv, hsBy2,
    hs₁_ge13, hs₂_ge3, hsB_ge7, hs_ge39,
    hb_p9, hb_p5, hb_p1, hb_p5_sB, ⟨hy₀_le, hz₁_le, hy7⟩, ⟨hv4, hv18⟩, ⟨hn_sB, hn9_sB⟩,
    hm_lt_imp⟩

/-- **[Bloc 3 — Théorème 9]** Bornes *abc* effectives sur la 3-factorisation généralisée lorsque
`5 ≤ P.α` et `3 ∣ (P.α + 1) / 2` (`r := (P.α + 1) / 2 / 3`) : divisibilités `y₀ * z₁ ∣ y`,
`z₂ ∣ x`, `sB ∣ s₀ * s₁`, bornes sur `(P.p : ℝ) ^ (15 * r - 14)`, `P.p ^ k`, `P.p ^ P.α`,
`y ^ 7`, `x ^ 7`, et pour `3 ≤ r` sur `(P.p : ℝ) ^ (21 * r - 27)` et `sA`. -/
theorem alpha_mod_six_eq_five_third_factor_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let k := (P.α + 1) / 2
    let r := k / 3
    ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
      0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      s₁ * s₂ ∣ 3 * P.s ∧ 7 ≤ sB ∧ 39 ≤ P.s ∧
      (y₀ * z₁ ∣ y ∧ z₂ ∣ x ∧ sB ∣ s₀ * s₁ ∧ s₁ * s₂ ≤ 3 * P.s ∧
        s₁ * s₂ ≤ 3 * radical P.index) ∧
      ((P.p : ℝ) ^ (15 * r - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
        (5 : ℝ) ^ (15 * r - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7) ∧
      (((P.p ^ k : ℕ) : ℝ) < 2187 ^ 3 * K (1 / 6) ^ 36 * (sB : ℝ) ^ 21 ∧
        ((P.p ^ P.α : ℕ) : ℝ) < 2187 ^ 6 * K (1 / 6) ^ 72 * (sB : ℝ) ^ 42) ∧
      ((y₀ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 ∧ (z₁ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 ∧
        (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ (3 * r + 7)) ∧
      ((z₂ : ℝ) ^ 7 ≤ (x : ℝ) ^ 7 ∧ (x : ℝ) ^ 7 < K (1 / 6) ^ 6 * (P.p : ℝ) ^ (3 * r + 7)) ∧
      (3 ≤ r →
        (P.p : ℝ) ^ (21 * r - 27) < K (1 / 8) ^ 16 * (sA : ℝ) ^ 9 ∧
        ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45) ∧
      (((s₁ * s₂ : ℕ) : ℝ) ^ 7 ≤ 2187 * (P.s : ℝ) ^ 7 ∧
        128 * (P.p : ℝ) ^ (5 * P.α - 16) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7) := by
  intro k r
  set Q := P.p ^ r
  have hp5 : 5 ≤ P.p := hp5_lbf P
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  obtain ⟨_, hr1, h3r, _, _, _, hA_split, hB_split, _, _, _, _, _, _,
      s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
      hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq,
      hs12_dvd_3s, hs12_dvd_3rad, _, _, _, _,
      _, hsB_ge7, _, _, hs_ge39, _, _, _, _, _, _, _⟩ :=
    alpha_mod_six_eq_five_three_factorization n P hα5 hk3
  have hB_half_eq : sB * y ^ 2 = (s₀ * s₁) * (y₀ * z₁) ^ 2 := by
    have h2F0 : 2 * ((Q + 1) / 2) = Q + 1 := by
      have hQ_odd : Odd Q := (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow
      have hQ2 := Nat.odd_iff.mp hQ_odd
      omega
    have h2 : 2 * (sB * y ^ 2) = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by
      calc
        2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
        _ = P.p ^ k + 1 := hB_fac.symm
        _ = (Q + 1) * (Q ^ 2 - Q + 1) := hB_split
        _ = (2 * ((Q + 1) / 2)) * (Q ^ 2 - Q + 1) := by rw [h2F0]
        _ = (2 * (s₀ * y₀ ^ 2)) * (s₁ * z₁ ^ 2) := by rw [hF0_fac, hF1_fac]
        _ = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by ring
    omega
  have hs01_pos : 0 < s₀ * s₁ := Nat.mul_pos hs₀_pos hs₁_pos
  have hy0z1_pos : 0 < y₀ * z₁ := Nat.mul_pos hy₀_pos hz₁_pos
  have hsB_div := squarefree_dvd_and_sq_dvd_of_mul_sq_eq_lbf hsB_sf hsB_pos hs01_pos hy_pos
    hy0z1_pos hB_half_eq
  have hsA_half_eq : sA * x ^ 2 = (σ 1 (P.p ^ (r - 1)) * s₂) * z₂ ^ 2 := by
    calc
      sA * x ^ 2 = σ 1 (P.p ^ (k - 1)) := hA_fac.symm
      _ = σ 1 (P.p ^ (r - 1)) * (Q ^ 2 + Q + 1) := hA_split
      _ = σ 1 (P.p ^ (r - 1)) * (s₂ * z₂ ^ 2) := by rw [hF2_fac]
      _ = (σ 1 (P.p ^ (r - 1)) * s₂) * z₂ ^ 2 := by ring
  have hσr_pos : 0 < σ 1 (P.p ^ (r - 1)) := by
    rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
    have hpow_pos : 0 < P.p ^ (r - 1) := pow_pos P.hp_prime.pos (r - 1)
    omega
  have hz₂_dvd_x : z₂ ∣ x :=
    (squarefree_dvd_and_sq_dvd_of_mul_sq_eq_lbf hsA_sf hsA_pos (Nat.mul_pos hσr_pos hs₂_pos)
      hx_pos hz₂_pos hsA_half_eq).2
  have hs12_le_3s : s₁ * s₂ ≤ 3 * P.s :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) P.hs_pos) hs12_dvd_3s
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self (index_pos_lbf P).ne').2
  have hs12_le_3rad : s₁ * s₂ ≤ 3 * radical P.index :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) hrad_d_pos) hs12_dvd_3rad
  have hhalf := alpha_ge_five_half_equations_abc_bounds K hABC n P hα5
  have hB_abc := hhalf.1 sB y hsB_pos hy_pos hB_fac
  have hA_abc := hhalf.2 sA x hsA_pos hx_pos hA_fac
  have h15r : (P.p : ℝ) ^ (15 * r - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
    have h := hB_abc.2.2.1
    have h5k : 5 * k - 14 = 15 * r - 14 := by omega
    rwa [h5k] at h
  have h5_15r : (5 : ℝ) ^ (15 * r - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
    have h5p : (5 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp5
    have hpow : (5 : ℝ) ^ (15 * r - 14) ≤ (P.p : ℝ) ^ (15 * r - 14) :=
      pow_le_pow_left₀ (by norm_num) h5p _
    exact lt_of_le_of_lt hpow h15r
  have hy₀_le : (y₀ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 := by
    have hle : y₀ ≤ y := Nat.le_of_dvd hy_pos (dvd_trans ⟨z₁, rfl⟩ hsB_div.2)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 7
  have hz₁_le : (z₁ : ℝ) ^ 7 ≤ (y : ℝ) ^ 7 := by
    have hle : z₁ ≤ y := Nat.le_of_dvd hy_pos (dvd_trans ⟨y₀, by ring⟩ hsB_div.2)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 7
  have hy7 : (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ (3 * r + 7) := by
    have h := hB_abc.2.1
    have hk7 : k + 7 = 3 * r + 7 := by omega
    rwa [hk7] at h
  have hz₂_le : (z₂ : ℝ) ^ 7 ≤ (x : ℝ) ^ 7 := by
    have hle : z₂ ≤ x := Nat.le_of_dvd hx_pos hz₂_dvd_x
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 7
  have hx7 : (x : ℝ) ^ 7 < K (1 / 6) ^ 6 * (P.p : ℝ) ^ (3 * r + 7) := by
    have h1 := hA_abc.1 (1 / 6) (by norm_num)
    have hpow6 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 6 ≠ 0)
    have hL6 : ((x : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (6 : ℕ) = (x : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ _) 6, ← Real.rpow_mul (Nat.cast_nonneg x)]
      have h7 : (1 + (1 / 6 : ℝ)) * (6 : ℕ) = (7 : ℕ) := by norm_num
      rw [h7, Real.rpow_natCast]
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hR6 :
        (K (1 / 6) * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * (1 / 6 : ℝ))) ^ (6 : ℕ) =
          K (1 / 6) ^ 6 * (P.p : ℝ) ^ (3 * r + 7) := by
      rw [mul_pow, ← Real.rpow_natCast ((P.p : ℝ) ^ _) 6, ← Real.rpow_mul hp_rpos.le]
      have hexp : (1 + ((k + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) * (6 : ℕ) = ((3 * r + 7 : ℕ) : ℝ) := by
        have hk3r : k = 3 * r := h3r.symm
        rw [hk3r]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rwa [hL6, hR6] at hpow6
  have hr3_imp : 3 ≤ r →
      (P.p : ℝ) ^ (21 * r - 27) < K (1 / 8) ^ 16 * (sA : ℝ) ^ 9 ∧
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 := by
    intro hr3
    have hα9 : 9 ≤ P.α := by omega
    have hA9 := hA_abc.2 hα9
    have h7k : 7 * k - 27 = 21 * r - 27 := by omega
    exact ⟨h7k ▸ hA9.2.1, hA9.2.2.2.2⟩
  have hs12_pow : ((s₁ * s₂ : ℕ) : ℝ) ^ 7 ≤ 2187 * (P.s : ℝ) ^ 7 := by
    have hle_r : ((s₁ * s₂ : ℕ) : ℝ) ≤ 3 * (P.s : ℝ) := by exact_mod_cast hs12_le_3s
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hle_r 7
    have h37 : (3 * (P.s : ℝ)) ^ 7 = 2187 * (P.s : ℝ) ^ 7 := by
      rw [mul_pow]
      norm_num
    rwa [h37] at hpow
  have hp5α : 128 * (P.p : ℝ) ^ (5 * P.α - 16) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7 :=
    (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).1
  exact ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
    hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, hs_eq, hv_eq, hA_fac, hB_fac,
    hs12_dvd_3s, hsB_ge7, hs_ge39,
    ⟨hsB_div.2, hz₂_dvd_x, hsB_div.1, hs12_le_3s, hs12_le_3rad⟩,
    ⟨h15r, h5_15r⟩, ⟨hB_abc.2.2.2.1, hB_abc.2.2.2.2⟩,
    ⟨hy₀_le, hz₁_le, hy7⟩, ⟨hz₂_le, hx7⟩, hr3_imp, ⟨hs12_pow, hp5α⟩⟩

private theorem radical_le_prod_filter_prime_lbf {M : ℕ} {S : Finset ℕ}
    (hsub : M.primeFactors ⊆ S) :
    radical M ≤ ∏ q ∈ S.filter Nat.Prime, q := by
  unfold radical
  refine Finset.prod_le_prod_of_subset_of_one_le (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  · exact (Finset.mem_filter.mp hq).2.one_le

private theorem mod_six_eq_five_captured_finite_core_lbf (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S : ℕ) (S_p : Finset ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
          0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
          Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
          ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
          ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
          ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
          P.s = sA * sB ∧ P.v = x * y ∧
          (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
            (9 ≤ P.α ∧ sA ≤ S)) ∧
          t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
      (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite := by
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  set R₀ : ℕ := max R (∏ q ∈ S_p.filter Nat.Prime, q)
  obtain ⟨B_B, hB_B⟩ := exists_nat_gt ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42)
  obtain ⟨B_A, hB_A⟩ := exists_nat_gt (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45)
  obtain ⟨B_C, hB_C⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R₀
  set B : ℕ := max (max B_B B_A) B_C
  constructor
  · refine ((Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ
        Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B :
          Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
    rintro t ⟨n, hodd, hperf, P, hα5, hk3, s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac,
      hs_eq, hv_eq, hcond, rfl⟩
    have hpα_lt : P.p ^ P.α < B := by
      have hbound_B : sB ≤ S → P.p ^ P.α < B_B := fun hsB_le ↦ by
        have hlt := ((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).1 sB y
          hsB_pos hy_pos hB_fac).2.2.2.2
        have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hsB_le (le_max_left S 1)
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 42
        exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hlt
          (mul_le_mul_of_nonneg_left hpow (by positivity))) hB_B)
      rcases hcond with hsB_le | hs01_le | hs_le | hrad | hsub | ⟨hα9, hsA_le⟩
      · exact lt_of_lt_of_le (hbound_B hsB_le) (le_trans (le_max_left _ _) (le_max_left _ _))
      · set k := (P.α + 1) / 2
        set r := k / 3
        set Q := P.p ^ r
        have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
        have h3r : 3 * r = k := Nat.mul_div_cancel' hk3
        have hQ_odd : Odd Q := (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow
        have hQ1 : 1 ≤ Q := pow_pos P.hp_prime.pos r
        have hQ2_le : Q ≤ Q ^ 2 := by
          calc Q = Q * 1 := (mul_one Q).symm
            _ ≤ Q * Q := Nat.mul_le_mul_left Q hQ1
            _ = Q ^ 2 := (sq Q).symm
        have hB_half_eq : sB * y ^ 2 = (s₀ * s₁) * (y₀ * z₁) ^ 2 := by
          have hQ2 : Q % 2 = 1 := Nat.odd_iff.mp hQ_odd
          have h2F0 : 2 * ((Q + 1) / 2) = Q + 1 := by omega
          have hB_split : P.p ^ k + 1 = (Q + 1) * (Q ^ 2 - Q + 1) := by
            have hpk : P.p ^ k = Q ^ 3 := by
              dsimp only [Q]
              rw [← h3r, mul_comm 3 r, pow_mul]
            rw [hpk]
            zify [hQ2_le]
            ring
          have h2 : 2 * (sB * y ^ 2) = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by
            calc
              2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
              _ = P.p ^ k + 1 := hB_fac.symm
              _ = (Q + 1) * (Q ^ 2 - Q + 1) := hB_split
              _ = (2 * ((Q + 1) / 2)) * (Q ^ 2 - Q + 1) := by rw [h2F0]
              _ = (2 * (s₀ * y₀ ^ 2)) * (s₁ * z₁ ^ 2) := by rw [hF0_fac, hF1_fac]
              _ = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by ring
          omega
        have hsB_dvd := (squarefree_dvd_and_sq_dvd_of_mul_sq_eq_lbf hsB_sf hsB_pos
          (Nat.mul_pos hs₀_pos hs₁_pos) hy_pos (Nat.mul_pos hy₀_pos hz₁_pos) hB_half_eq).1
        have hsB_le : sB ≤ S := le_trans (Nat.le_of_dvd (Nat.mul_pos hs₀_pos hs₁_pos) hsB_dvd) hs01_le
        exact lt_of_lt_of_le (hbound_B hsB_le) (le_trans (le_max_left _ _) (le_max_left _ _))
      · have hsB_le : sB ≤ S :=
          le_trans (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hs_eq, mul_comm]⟩) hs_le
        exact lt_of_lt_of_le (hbound_B hsB_le) (le_trans (le_max_left _ _) (le_max_left _ _))
      · have hn_lt := hB_C n hodd hperf P (le_trans hrad (le_max_left _ _))
        have hpα_le_n : P.p ^ P.α ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact Nat.le_mul_of_pos_right _ (pow_pos (m_pos_lbf P) 2)
        exact lt_of_le_of_lt hpα_le_n (lt_of_lt_of_le hn_lt (le_max_right _ _))
      · have hn_lt := hB_C n hodd hperf P
          (le_trans (radical_le_prod_filter_prime_lbf hsub) (le_max_right _ _))
        have hpα_le_n : P.p ^ P.α ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact Nat.le_mul_of_pos_right _ (pow_pos (m_pos_lbf P) 2)
        exact lt_of_le_of_lt hpα_le_n (lt_of_lt_of_le hn_lt (le_max_right _ _))
      · have hlt := (((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).2 sA x
          hsA_pos hx_pos hA_fac).2 hα9).2.2.2.2
        have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hsA_le (le_max_left S 1)
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 45
        have hpα_lt_A : P.p ^ P.α < B_A :=
          Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hlt
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK8_pos.le 80))) hB_A)
        exact lt_of_lt_of_le hpα_lt_A (le_trans (le_max_right _ _) (le_max_left _ _))
    have hp5 : 5 ≤ P.p := hp5_lbf P
    have hk_eq : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
    have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
    have hr1 : 1 ≤ (P.α + 1) / 2 / 3 := by omega
    have hp_lt : P.p < B := by
      have hp_le : P.p ≤ P.p ^ P.α := by
        calc P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact lt_of_le_of_lt hp_le hpα_lt
    have hα_lt : P.α < B := lt_trans (Nat.lt_pow_self P.hp_prime.one_lt) hpα_lt
    have hstruct := alpha_ge_five_s_arith_structure n hodd hperf P hα5
    have hs_lt : P.s < B := lt_trans hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpα_lt
    have hv_lt : P.v < B := by
      have hv_le : P.v ≤ P.s * P.v ^ 2 := by
        have hv_v2 : P.v ≤ P.v ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right P.v P.hv_pos
        exact le_trans hv_v2 (Nat.le_mul_of_pos_left (P.v ^ 2) P.hs_pos)
      exact lt_trans (lt_of_le_of_lt hv_le hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hpα_lt
    have hsB_lt : sB < B :=
      lt_of_le_of_lt (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hs_eq, mul_comm]⟩) hs_lt
    set Q := P.p ^ ((P.α + 1) / 2 / 3)
    have hQ2_lt : 2 * Q ^ 2 < P.p ^ P.α := by
      have h2r1 : 2 * ((P.α + 1) / 2 / 3) + 1 ≤ P.α := by omega
      have h2lt : 2 * Q ^ 2 < P.p * Q ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega)
        (pow_pos (pow_pos P.hp_prime.pos _) 2)
      have hpow : P.p * Q ^ 2 = P.p ^ (2 * ((P.α + 1) / 2 / 3) + 1) := by
        dsimp only [Q]
        rw [← pow_mul, mul_comm ((P.α + 1) / 2 / 3) 2, ← pow_succ']
      rw [hpow] at h2lt
      exact lt_of_lt_of_le h2lt (Nat.pow_le_pow_right P.hp_prime.pos h2r1)
    have hs₀_lt : s₀ < B := by
      have hs₀_le : s₀ ≤ (Q + 1) / 2 := by
        have h1 : s₀ ≤ s₀ * y₀ ^ 2 := Nat.le_mul_of_pos_right s₀ (pow_pos hy₀_pos 2)
        omega
      have hQ_le : Q ≤ Q ^ 2 := by
        calc Q = Q * 1 := (mul_one Q).symm
          _ ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
          _ = Q ^ 2 := (sq Q).symm
      have hlt_pα : s₀ < P.p ^ P.α := by omega
      exact lt_trans hlt_pα hpα_lt
    have hs₁_lt : s₁ < B := by
      have hs₁_le : s₁ ≤ Q ^ 2 - Q + 1 := by
        have h1 : s₁ ≤ s₁ * z₁ ^ 2 := Nat.le_mul_of_pos_right s₁ (pow_pos hz₁_pos 2)
        omega
      have hQ_ge2 : 2 ≤ Q := by
        calc 2 ≤ P.p := by omega
          _ = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ Q := Nat.pow_le_pow_right P.hp_prime.pos hr1
      have hlt_pα : s₁ < P.p ^ P.α := by omega
      exact lt_trans hlt_pα hpα_lt
    have hs₂_lt : s₂ < B := by
      have hs₂_le : s₂ ≤ Q ^ 2 + Q + 1 := by
        have h1 : s₂ ≤ s₂ * z₂ ^ 2 := Nat.le_mul_of_pos_right s₂ (pow_pos hz₂_pos 2)
        omega
      have hQ_ge2 : 2 ≤ Q := by
        calc 2 ≤ P.p := by omega
          _ = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ Q := Nat.pow_le_pow_right P.hp_prime.pos hr1
      have hQ1_le : Q + 1 ≤ Q ^ 2 := by
        calc Q + 1 ≤ Q + Q := by omega
          _ = 2 * Q := by ring
          _ ≤ Q * Q := Nat.mul_le_mul_right Q hQ_ge2
          _ = Q ^ 2 := (sq Q).symm
      have hlt_pα : s₂ < P.p ^ P.α := by omega
      exact lt_trans hlt_pα hpα_lt
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    exact ⟨hp_lt, hα_lt, hs₀_lt, hs₁_lt, hs₂_lt, hsB_lt, hs_lt, hv_lt⟩
  · have hglob := (global_tight_captured_odd_perfect_finite_of_abc a b hb_pos hab R S S_p).1 K hABC
    refine hglob.subset ?_
    rintro n ⟨hodd, hperf, P, hα5, _, hcap⟩
    refine ⟨hodd, hperf, P, ?_⟩
    rcases hcap with hrad | hsub | ⟨hm_lt, hclause⟩
    · exact Or.inr (Or.inl hrad)
    · exact Or.inr (Or.inr (Or.inl hsub))
    · refine Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, ?_⟩))
      rcases hclause with hsb | hs_le | hsB | hsA
      · exact Or.inl hsb
      · right; left
        obtain ⟨_, _, _, sA, sB, _, y, _, hsB_pos, _, hy_pos, _, _, _, _, _, _,
            hs_eq, _, _, hB_fac, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
        exact ⟨sB, y, hsB_pos, hy_pos, hB_fac,
          le_trans (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hs_eq, mul_comm]⟩) hs_le⟩
      · exact Or.inr (Or.inl hsB)
      · exact Or.inr (Or.inr hsA)

/-- **[Bloc 3 — Théorème 10]** Finitude unifiée sous chacune des 4 variantes de *abc*
(`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) pour le Verrou B en `α ≡ 5 [MOD 6]` :
8-uplets `(P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)` et entiers `n` capturés. -/
theorem alpha_mod_six_eq_five_captured_finite_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ) (S_p : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S)) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite) ∧
    (ABCConjectureStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S)) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S)) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite) ∧
    (BakerExplicitABCStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S)) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite) := by
  refine ⟨fun K hABC ↦ mod_six_eq_five_captured_finite_core_lbf K hABC a b hb_pos hab R S S_p,
    fun hABC ↦ ?_,
    fun K hNT ↦ mod_six_eq_five_captured_finite_core_lbf (K 3) (effective_abc_of_nterm_abc K hNT)
      a b hb_pos hab R S S_p,
    fun hBaker ↦ ?_⟩
  · classical
    obtain ⟨K, hEff⟩ : ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K :=
      ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ by
        simp only [dite_eq_left, hε]
        exact (hABC ε hε).choose_spec⟩
    exact mod_six_eq_five_captured_finite_core_lbf K hEff a b hb_pos hab R S S_p
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact mod_six_eq_five_captured_finite_core_lbf K hEff a b hb_pos hab R S S_p

/-- **[Bloc 3 — Théorème 11]** Bornes directes sur la demi-équation B `P.p ^ k + 1 = 2 * sB * y ^ 2`
sous `BakerExplicitABCStmt` (encadrement de `halfBBakerOmega`, borne paramétrique en `ε`, et
élimination symbolique à `ε = 1 / 12` via `B = 12 ^ 12`) et sous `NTermABCConjectureStmt K`
(via `EffectiveABCConjectureStmt (K 3)`). -/
theorem lock_b_half_baker_and_nterm_abc_bounds :
    (BakerExplicitABCStmt →
      ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
          let k := (P.α + 1) / 2
          ∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
            Odd P.p ∧ Odd sB ∧ Odd y ∧
            3 ≤ halfBBakerOmega P.p k sB y ∧
            halfBBakerOmega P.p k sB y ≤ 2 + omega sB + omega y ∧
            (∀ ε : ℝ, 0 < ε →
              (P.p : ℝ) ^ k <
                C * ε ^ (-(halfBBakerOmega P.p k sB y : ℤ)) *
                  ((2 * P.p * sB * y : ℕ) : ℝ) ^ (1 + ε)) ∧
            (P.p : ℝ) ^ (5 * k - 14) < 2187 * C₁ * (sB : ℝ) ^ 7 ∧
            ((P.p ^ k : ℕ) : ℝ) < 2187 ^ 3 * C₁ ^ 3 * (sB : ℝ) ^ 21 ∧
            ((P.p ^ P.α : ℕ) : ℝ) < 2187 ^ 6 * C₁ ^ 6 * (sB : ℝ) ^ 42 ∧
            (y : ℝ) ^ 14 < 16384 * C₁ * (P.p : ℝ) ^ (2 * k + 14)) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      EffectiveABCConjectureStmt (K 3) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 5 →
        ∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
          P.s = s₂ * sB ∧ P.v = z₂ * y ∧
          (P.p : ℝ) ^ 5 < 177147 * K 3 (1 / 10) ^ 20 * (sB : ℝ) ^ 11 ∧
          (n : ℝ) < (P.index : ℝ) * 177147 ^ 2 * K 3 (1 / 10) ^ 40 * (sB : ℝ) ^ 22) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
        let k := (P.α + 1) / 2
        let r := k / 3
        ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
          0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
          P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧
          (P.p : ℝ) ^ (15 * r - 14) < 2187 * K 3 (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
          ((P.p ^ P.α : ℕ) : ℝ) < 2187 ^ 6 * K 3 (1 / 6) ^ 72 * (sB : ℝ) ^ 42)) := by
  constructor
  · rintro ⟨C, hC_pos, hBaker⟩
    obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 12 ^ 12 := ⟨12 ^ 12, rfl⟩
    have hB_pos : 1 ≤ B := by
      rw [hB_eq]
      exact pow_pos (by decide : 0 < 12) 12
    obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = C ^ 12 * (B : ℝ) ^ B := ⟨_, rfl⟩
    have hC₁_pos : 0 < C₁ := by
      rw [hC₁_eq]
      have hB_rpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      positivity
    refine ⟨C, C₁, hC_pos, hC₁_pos, fun n _ _ P hα5 sB y hsB_pos hy_pos hB_eq_nat ↦ ?_⟩
    set k := (P.α + 1) / 2
    change P.p ^ k + 1 = 2 * sB * y ^ 2 at hB_eq_nat
    have hB_eq_mul : P.p ^ k + 1 = 2 * (sB * y ^ 2) := by rw [hB_eq_nat]; ring
    have hp5 : 5 ≤ P.p := hp5_lbf P
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
    have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
    have hk3 : 3 ≤ k := by omega
    have hpk_mod4 : P.p ^ k % 4 = 1 := by
      rw [Nat.pow_mod, P.hp4, one_pow]
      decide
    have hsBy2_odd : Odd (sB * y ^ 2) := by
      rw [Nat.odd_iff]
      omega
    have hsB_odd : Odd sB := odd_of_dvd_odd_lbf hsBy2_odd ⟨y ^ 2, rfl⟩
    have hy_odd : Odd y := odd_of_dvd_odd_lbf hsBy2_odd ⟨sB * y, by ring⟩
    set M : ℕ := 1 * P.p ^ k * (2 * sB * y ^ 2)
    have hM_pos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos Nat.zero_lt_one (pow_pos P.hp_prime.pos k))
        (Nat.mul_pos (Nat.mul_pos (by decide) hsB_pos) (pow_pos hy_pos 2))
    have h2_mem : 2 ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, ⟨P.p ^ k * sB * y ^ 2, by dsimp only [M]; ring⟩, hM_pos.ne'⟩
    have hp_mem : P.p ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨P.hp_prime, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) 1) _,
        hM_pos.ne'⟩
    have hpk_ge5 : 5 ^ 3 ≤ P.p ^ k := by
      calc 5 ^ 3 ≤ P.p ^ 3 := Nat.pow_le_pow_left hp5 3
        _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos hk3
    have hsBy2_gt1 : 1 < sB * y ^ 2 := by omega
    obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr hsBy2_gt1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_sBy2 : q ∣ sB * y ^ 2 := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_odd : Odd q := odd_of_dvd_odd_lbf hsBy2_odd hq_dvd_sBy2
    have hq_ne2 : q ≠ 2 := by
      have := Nat.odd_iff.mp hq_odd
      omega
    have hq_ne_p : q ≠ P.p := by
      intro hqp
      have hq_pk1 : q ∣ P.p ^ k + 1 := dvd_trans hq_dvd_sBy2 ⟨2, by rw [hB_eq_nat]; ring⟩
      have hq_pk : q ∣ P.p ^ k := hqp ▸ dvd_pow_self P.p (by omega : k ≠ 0)
      have hq_1 : q ∣ 1 := (Nat.dvd_add_right hq_pk).mp hq_pk1
      exact hq_prime.not_dvd_one hq_1
    have hq_mem_M : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq_prime, by
        simpa only [M, mul_assoc] using
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq_dvd_sBy2 2) (1 * P.p ^ k),
        hM_pos.ne'⟩
    have hW_lb : 3 ≤ halfBBakerOmega P.p k sB y := by
      unfold halfBBakerOmega omega
      have hsub : ({2, P.p, q} : Finset ℕ) ⊆ M.primeFactors := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact h2_mem
        · exact hp_mem
        · exact hq_mem_M
      have hp_ne2 : P.p ≠ 2 := by omega
      have hcard3 : ({2, P.p, q} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
          Finset.card_pair (fun h ↦ hq_ne_p h.symm)]
      rw [← hcard3]
      exact Finset.card_le_card hsub
    have hW_ub : halfBBakerOmega P.p k sB y ≤ 2 + omega sB + omega y := by
      have hsub :
          M.primeFactors ⊆ insert 2 (insert P.p (sB.primeFactors ∪ y.primeFactors)) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
        dsimp only [M] at hr_dvd
        rw [one_mul] at hr_dvd
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union]
        rcases hr_prime.dvd_mul.mp hr_dvd with hpk | hright
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hr_prime P.hp_prime).mp (hr_prime.dvd_of_dvd_pow hpk)
        · rcases hr_prime.dvd_mul.mp hright with h2sB | hy2
          · rcases hr_prime.dvd_mul.mp h2sB with h2 | hsB
            · left; exact (Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp h2
            · right; right; left
              exact Nat.mem_primeFactors.mpr ⟨hr_prime, hsB, hsB_pos.ne'⟩
          · right; right; right
            exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_prime.dvd_of_dvd_pow hy2, hy_pos.ne'⟩
      unfold halfBBakerOmega omega
      change M.primeFactors.card ≤ _
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le 2 (insert P.p (sB.primeFactors ∪ y.primeFactors))
      have h3 := Finset.card_insert_le P.p (sB.primeFactors ∪ y.primeFactors)
      have h4 := Finset.card_union_le sB.primeFactors y.primeFactors
      omega
    set R_B : ℕ := 2 * P.p * sB * y
    have hRB_pos : 0 < R_B :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
    have hrad_le : radical M ≤ R_B := by
      refine radical_le_of_primeFactors_dvd hRB_pos fun r hr ↦ ?_
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
      dsimp only [M] at hr_dvd
      rw [one_mul] at hr_dvd
      rcases hr_prime.dvd_mul.mp hr_dvd with hpk | hright
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hpk) 2) sB) y
      · rcases hr_prime.dvd_mul.mp hright with h2sB | hy2
        · rcases hr_prime.dvd_mul.mp h2sB with h2 | hsB
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 P.p) sB) y
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsB (2 * P.p)) y
        · exact dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hy2) _
    have hparam : ∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ k <
          C * ε ^ (-(halfBBakerOmega P.p k sB y : ℤ)) * (R_B : ℝ) ^ (1 + ε) := by
      intro ε hε
      have heq_abc : 1 + P.p ^ k = 2 * sB * y ^ 2 := by omega
      have hb := hBaker ε hε 1 (P.p ^ k) (2 * sB * y ^ 2) Nat.zero_lt_one
        (pow_pos P.hp_prime.pos k) heq_abc (Nat.coprime_one_left _)
      change ((2 * sB * y ^ 2 : ℕ) : ℝ) <
          C * ε ^ (-(halfBBakerOmega P.p k sB y : ℤ)) * (radical M : ℝ) ^ (1 + ε) at hb
      have hpk_lt : (P.p : ℝ) ^ k < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
        have hnat : P.p ^ k < 2 * sB * y ^ 2 := by omega
        have hcast : ((P.p ^ k : ℕ) : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow] at hcast
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le)
        (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact lt_of_lt_of_le (lt_trans hpk_lt hb) (mul_le_mul_of_nonneg_left hrpow (by positivity))
    have h12 : (P.p : ℝ) ^ (12 * k) < C₁ * (R_B : ℝ) ^ 14 := by
      have h1 := hparam (1 / 12) (by norm_num)
      have h13 : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
      have hinv : ((1 : ℝ) / 12) ^ (-(halfBBakerOmega P.p k sB y : ℤ)) =
          (12 : ℝ) ^ halfBBakerOmega P.p k sB y := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
      rw [h13, hinv] at h1
      have hp12 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 12 ≠ 0)
      have hL : ((P.p : ℝ) ^ k) ^ 12 = (P.p : ℝ) ^ (12 * k) := by
        rw [← pow_mul, mul_comm k 12]
      have hR13 : ((R_B : ℝ) ^ ((13 : ℝ) / 12)) ^ (12 : ℕ) = (R_B : ℝ) ^ 13 := by
        rw [← Real.rpow_natCast ((R_B : ℝ) ^ ((13 : ℝ) / 12)) 12,
          ← Real.rpow_mul (Nat.cast_nonneg R_B)]
        have h13' : (13 : ℝ) / 12 * (12 : ℕ) = (13 : ℕ) := by norm_num
        rw [h13', Real.rpow_natCast]
      have h12W : ((12 : ℝ) ^ halfBBakerOmega P.p k sB y) ^ 12 =
          (B : ℝ) ^ halfBBakerOmega P.p k sB y := by
        have h1212 : (12 : ℝ) ^ 12 = (B : ℝ) := by
          rw [hB_eq, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, mul_comm (halfBBakerOmega P.p k sB y) 12, pow_mul, h1212]
      have hBW_nat : B ^ halfBBakerOmega P.p k sB y ≤ B ^ B * R_B :=
        le_trans (pow_omega_le_pow_self_mul_radical B M hB_pos) (Nat.mul_le_mul_left _ hrad_le)
      have hBW : (B : ℝ) ^ halfBBakerOmega P.p k sB y ≤ (B : ℝ) ^ B * (R_B : ℝ) := by
        have hcast : ((B ^ halfBBakerOmega P.p k sB y : ℕ) : ℝ) ≤ ((B ^ B * R_B : ℕ) : ℝ) := by
          exact_mod_cast hBW_nat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      calc
        (P.p : ℝ) ^ (12 * k) = ((P.p : ℝ) ^ k) ^ 12 := hL.symm
        _ < (C * (12 : ℝ) ^ halfBBakerOmega P.p k sB y * (R_B : ℝ) ^ ((13 : ℝ) / 12)) ^ 12 := hp12
        _ = C ^ 12 * ((12 : ℝ) ^ halfBBakerOmega P.p k sB y) ^ 12 *
              ((R_B : ℝ) ^ ((13 : ℝ) / 12)) ^ 12 := by rw [mul_pow, mul_pow]
        _ = C ^ 12 * (B : ℝ) ^ halfBBakerOmega P.p k sB y * (R_B : ℝ) ^ 13 := by rw [h12W, hR13]
        _ ≤ C ^ 12 * ((B : ℝ) ^ B * (R_B : ℝ)) * (R_B : ℝ) ^ 13 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBW (pow_nonneg hC_pos.le 12)) (by positivity)
        _ = C₁ * (R_B : ℝ) ^ 14 := by
            rw [hC₁_eq]
            ring
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
    have hp5k : (P.p : ℝ) ^ (5 * k - 14) < 2187 * C₁ * (sB : ℝ) ^ 7 := by
      have hRB_sq_lt : R_B ^ 2 < 3 * P.p ^ (k + 2) * sB := by
        have h2pk1 : 2 * (P.p ^ k + 1) < 3 * P.p ^ k := by omega
        have hfac_pos : 0 < P.p ^ 2 * sB := Nat.mul_pos (pow_pos P.hp_prime.pos 2) hsB_pos
        have hpow : P.p ^ 2 * P.p ^ k = P.p ^ (k + 2) := by rw [← pow_add]; congr 1; omega
        calc
          R_B ^ 2 = (P.p ^ 2 * sB) * (2 * (2 * sB * y ^ 2)) := by dsimp only [R_B]; ring
          _ = (P.p ^ 2 * sB) * (2 * (P.p ^ k + 1)) := by rw [← hB_eq_nat]
          _ < (P.p ^ 2 * sB) * (3 * P.p ^ k) := Nat.mul_lt_mul_of_pos_left h2pk1 hfac_pos
          _ = 3 * (P.p ^ 2 * P.p ^ k) * sB := by ring
          _ = 3 * P.p ^ (k + 2) * sB := by rw [hpow]
      have hRB2_r : (R_B : ℝ) ^ 2 < 3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ) := by
        have hcast : ((R_B ^ 2 : ℕ) : ℝ) < ((3 * P.p ^ (k + 2) * sB : ℕ) : ℝ) := by
          exact_mod_cast hRB_sq_lt
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hRB14_lt : (R_B : ℝ) ^ 14 < 2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7 := by
        have h7 := pow_lt_pow_left₀ hRB2_r (sq_nonneg _) (by decide : 7 ≠ 0)
        have hL7 : ((R_B : ℝ) ^ 2) ^ 7 = (R_B : ℝ) ^ 14 := by rw [← pow_mul]
        have hR7 : (3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ)) ^ 7 =
            2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7 := by
          rw [mul_pow, mul_pow, ← pow_mul]
          have h37 : (3 : ℝ) ^ 7 = 2187 := by norm_num
          have h7k : (k + 2) * 7 = 7 * k + 14 := by ring
          rw [h37, h7k]
        rwa [hL7, hR7] at h7
      have hsplit : (P.p : ℝ) ^ (12 * k) =
          (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ (7 * k + 14) := by
        rw [← pow_add]
        congr 1
        omega
      have hcomb :
          (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ (7 * k + 14) <
            (2187 * C₁ * (sB : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * k + 14) := by
        calc
          (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ (7 * k + 14)
            = (P.p : ℝ) ^ (12 * k) := hsplit.symm
          _ < C₁ * (R_B : ℝ) ^ 14 := h12
          _ < C₁ * (2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7) :=
              mul_lt_mul_of_pos_left hRB14_lt hC₁_pos
          _ = (2187 * C₁ * (sB : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * k + 14) := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hpk_bound : ((P.p ^ k : ℕ) : ℝ) < 2187 ^ 3 * C₁ ^ 3 * (sB : ℝ) ^ 21 := by
      have hcube := pow_lt_pow_left₀ hp5k (by positivity) (by decide : 3 ≠ 0)
      have hle : ((P.p ^ k : ℕ) : ℝ) ≤ ((P.p : ℝ) ^ (5 * k - 14)) ^ 3 := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (2187 * C₁ * (sB : ℝ) ^ 7) ^ 3 = 2187 ^ 3 * C₁ ^ 3 * (sB : ℝ) ^ 21 := by ring
      rw [hR] at hcube
      exact lt_of_le_of_lt hle hcube
    have hpα_bound : ((P.p ^ P.α : ℕ) : ℝ) < 2187 ^ 6 * C₁ ^ 6 * (sB : ℝ) ^ 42 := by
      have hsq := pow_lt_pow_left₀ hpk_bound (by positivity) (by decide : 2 ≠ 0)
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ k : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (2187 ^ 3 * C₁ ^ 3 * (sB : ℝ) ^ 21) ^ 2 =
          2187 ^ 6 * C₁ ^ 6 * (sB : ℝ) ^ 42 := by ring
      rw [hR] at hsq
      exact lt_of_le_of_lt hle hsq
    have hy14 : (y : ℝ) ^ 14 < 16384 * C₁ * (P.p : ℝ) ^ (2 * k + 14) := by
      have hyRB_nat : y * R_B < 2 * P.p ^ (k + 1) := by
        have hlt : 2 * sB * y ^ 2 < 2 * P.p ^ k := by omega
        calc
          y * R_B = P.p * (2 * sB * y ^ 2) := by dsimp only [R_B]; ring
          _ < P.p * (2 * P.p ^ k) := Nat.mul_lt_mul_of_pos_left hlt P.hp_prime.pos
          _ = 2 * (P.p * P.p ^ k) := by ring
          _ = 2 * P.p ^ (k + 1) := by rw [← pow_succ']
      have hyRB_r : (y : ℝ) * (R_B : ℝ) < 2 * (P.p : ℝ) ^ (k + 1) := by
        have hcast : ((y * R_B : ℕ) : ℝ) < ((2 * P.p ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hyRB_nat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hyRB14 : ((y : ℝ) * (R_B : ℝ)) ^ 14 < 16384 * (P.p : ℝ) ^ (14 * k + 14) := by
        have h14 := pow_lt_pow_left₀ hyRB_r (by positivity) (by decide : 14 ≠ 0)
        have hR14 : (2 * (P.p : ℝ) ^ (k + 1)) ^ 14 = 16384 * (P.p : ℝ) ^ (14 * k + 14) := by
          rw [mul_pow, ← pow_mul]
          have h214 : (2 : ℝ) ^ 14 = 16384 := by norm_num
          have h14k : (k + 1) * 14 = 14 * k + 14 := by ring
          rw [h214, h14k]
        rwa [hR14] at h14
      have hsplit : (P.p : ℝ) ^ (14 * k + 14) =
          (P.p : ℝ) ^ (2 * k + 14) * (P.p : ℝ) ^ (12 * k) := by
        rw [← pow_add]
        congr 1
        ring
      have hy14_pos : (0 : ℝ) < (y : ℝ) ^ 14 := pow_pos (Nat.cast_pos.mpr hy_pos) 14
      have hcomb :
          (y : ℝ) ^ 14 * (P.p : ℝ) ^ (12 * k) <
            (16384 * C₁ * (P.p : ℝ) ^ (2 * k + 14)) * (P.p : ℝ) ^ (12 * k) := by
        calc
          (y : ℝ) ^ 14 * (P.p : ℝ) ^ (12 * k)
            < (y : ℝ) ^ 14 * (C₁ * (R_B : ℝ) ^ 14) := mul_lt_mul_of_pos_left h12 hy14_pos
          _ = C₁ * ((y : ℝ) * (R_B : ℝ)) ^ 14 := by rw [mul_pow]; ring
          _ < C₁ * (16384 * (P.p : ℝ) ^ (14 * k + 14)) := mul_lt_mul_of_pos_left hyRB14 hC₁_pos
          _ = (16384 * C₁ * (P.p : ℝ) ^ (2 * k + 14)) * (P.p : ℝ) ^ (12 * k) := by
              rw [hsplit]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    exact ⟨hp_odd, hsB_odd, hy_odd, hW_lb, hW_ub, hparam, hp5k, hpk_bound, hpα_bound, hy14⟩
  · intro K hNT
    have hEff := effective_abc_of_nterm_abc K hNT
    refine ⟨hEff, fun n hodd hperf P hα5 ↦ ?_, fun n hodd hperf P hα5 hk3 ↦ ?_⟩
    · obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
          _, _, _, _, hPs, hPv, _, _, _, _, _, _, _, _, hb_p5, _, _, ⟨hn_sB, _⟩, _⟩ :=
        alpha_five_effective_abc_tight_bounds (K 3) hEff n hodd hperf P hα5
      exact ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
        hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
        hPs, hPv, hb_p5, hn_sB⟩
    · obtain ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          _, _, _, _, _, hPs, hPv, _, _, hs12_dvd, _, _, _,
          ⟨h15r, _⟩, ⟨_, hpα⟩, _, _, _, _⟩ :=
        alpha_mod_six_eq_five_third_factor_abc_bounds (K 3) hEff n hodd hperf P hα5 hk3
      exact ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
        hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
        hPs, hPv, hs12_dvd, h15r, hpα⟩

/-- **[Bloc 3 — Théorème 12 (Réduction vers `OddPerfectTarget` par scission 3-facteurs,
anti-`IMP-12` strict)]** : sous `EffectiveABCConjectureStmt K` et l'**unique** borne finie
`GoalNoOddPerfectBelowStmt B`, scinde le Verrou B résiduel en trois sous-verrous disjoints :
1. `¬ (3 ∣ (P.α + 1) / 2)` (`5 ≤ P.α`) ;
2. `P.α = 5` avec les témoins exacts `(s₀, s₁, s₂, sB, y₀, z₁, z₂, y)` (`S < sB`) ;
3. `17 ≤ P.α` avec `3 ∣ (P.α + 1) / 2` et les témoins `(s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y)`
   (`s₁ * s₂ ∣ 3 * P.s`, `S < sB`, `S < sA`). -/
theorem no_odd_perfect_of_effective_abc_and_lock_b_three_factor_split (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_tight_residual_locks K hABC a b hb_pos hab
    R S B₁ B_p B₂ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_A hB_s hB_sB hB_sA hB_C hBelow ?_ hResC
  intro n hodd hperf P hα5 hm_lt hsb hrad hsB hsA
  by_cases hk3 : 3 ∣ (P.α + 1) / 2
  · have hα_odd_r : Odd ((P.α + 1) / 2 / 3) := by
      have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
      have := P.hα4
      rw [Nat.odd_iff]
      omega
    have hr1 : 1 ≤ (P.α + 1) / 2 / 3 := by
      have := Nat.odd_iff.mp hα_odd_r
      omega
    by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
    · have hα_eq5 : P.α = 5 := by
        have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
        have := P.hα4
        omega
      obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
          hPs, hPv, _⟩ := alpha_five_exact_three_factorization n P hα_eq5
      have hk_eq3 : (P.α + 1) / 2 = 3 := by omega
      have hS_sB : S < sB := hsB sB y hsB_pos hy_pos (by rwa [hk_eq3])
      refine hResB_alpha5 n hodd hperf P hα_eq5 (hα_eq5 ▸ hm_lt) (hα_eq5 ▸ hsb) hrad
        ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
          hPs, hPv, hS_sB⟩
    · have hα_ge17 : 17 ≤ P.α := by
        have hr_ge3 : 3 ≤ (P.α + 1) / 2 / 3 := by
          have := Nat.odd_iff.mp hα_odd_r
          omega
        have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
        have := P.hα4
        omega
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
          hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd, _⟩ :=
        alpha_mod_six_eq_five_three_factorization n P hα5 hk3
      have hS_sB : S < sB := hsB sB y hsB_pos hy_pos hB_fac
      have hS_sA : S < sA := hsA (by omega : 9 ≤ P.α) sA x hsA_pos hx_pos hA_fac
      exact hResB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hm_lt hsb hrad
        ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
          hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd, hS_sB, hS_sA⟩
  · exact hResB_not3 n hodd hperf P hα5 hk3 hm_lt hsb hrad hsB hsA

/-- **[Bloc 3 — Théorème 13 (Filtre anti-*spoof* et cas frontières `p = 3, 5, 313`, 100 %
symbolique `IMP-04`)]** : vérifie symboliquement `descartesSpoof` (`198585576189 % 36 = 9`,
`¬ Nat.Prime 22021`, `91 ∣ 22021 + 1`, `22021 % 3 = 1`, `22021 % 7 = 6 ≠ 1`), l'optimalité de
`5 ≤ p` et `13 ≤ p` lorsque `3 ∣ k` (`p = 3` avec `σ 1 (3 ^ 4) = 11 ^ 2` ; `p = 5` avec
`31` premier et `gcd(3, 21) = 3`), ainsi que le cas frontière `p = 313` (`313 ^ 2 + 313 + 1 = 3 * 181 ^ 2`,
`sA = 3` avec `ω(3) = 1`, `¬ (21 ≤ 3)`, `157` premier et `39 ≤ 157 * (313 ^ 2 - 313 + 1)`). -/
theorem descartesSpoof_and_p_eq_three_five_313_lock_b_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ 91 ∣ 22021 + 1 ∧ 22021 % 3 = 1 ∧ 22021 % 7 = 6 ∧ 22021 % 7 ≠ 1 ∧
      198585576189 % 36 = 9) ∧
    (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 3 ^ 2 - 3 + 1 = 7 ∧ 7 < 13) ∧
    (Nat.Prime (5 ^ 2 + 5 + 1) ∧ omega (5 ^ 2 + 5 + 1) = 1 ∧
      Nat.gcd ((5 + 1) / 2) (5 ^ 2 - 5 + 1) = 3 ∧
      Nat.gcd ((5 + 1) / 2) (5 ^ 2 - 5 + 1) ≠ 1 ∧
      σ 1 (5 ^ 5) = 2 * 217 * 3 ^ 2 ∧ 217 ≠ 1953) ∧
    (Nat.Prime 313 ∧ 313 % 4 = 1 ∧ 313 % 3 = 1 ∧
      313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧ omega 3 = 1 ∧ ¬ (21 ≤ 3) ∧
      Nat.Prime 157 ∧ 39 ≤ 157 * (313 ^ 2 - 313 + 1)) := by
  have hspoof_val : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  have hnp22021 : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨1159, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h | h <;> omega
  have hσ34 : σ 1 (3 ^ 4) = 11 ^ 2 := sq_sigma_three_pow_even_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  have h31_prime : Nat.Prime (5 ^ 2 + 5 + 1) := by norm_num
  have hω31 : omega (5 ^ 2 + 5 + 1) = 1 := by
    unfold omega
    rw [h31_prime.primeFactors, Finset.card_singleton]
  have hσ55 : σ 1 (5 ^ 5) = 2 * 217 * 3 ^ 2 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num
  have h313_prime : Nat.Prime 313 := by norm_num
  have h157_prime : Nat.Prime 157 := by norm_num
  have hω3 : omega 3 = 1 := by
    unfold omega
    rw [Nat.prime_three.primeFactors, Finset.card_singleton]
  exact ⟨⟨hspoof_val, hnp22021, ⟨242, by norm_num⟩, by decide, by decide, by decide, by norm_num⟩,
    ⟨hσ34, by decide, by decide⟩,
    ⟨h31_prime, hω31, by decide, by decide, hσ55, by decide⟩,
    ⟨h313_prime, by decide, by decide, by norm_num, hω3, by decide, h157_prime, by norm_num⟩⟩

end Strategy.Proofs
