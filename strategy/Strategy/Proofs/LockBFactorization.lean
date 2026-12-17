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

end Strategy.Proofs
