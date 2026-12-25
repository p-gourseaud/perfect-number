module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockBDrisDeepClosure
import Strategy.Proofs.LockBFactorization

/-!
# Lock C (`5 ≤ α`, `ω(d) ≤ 2`) — 100% 0-`Poly` Closure under `EffectiveABC` Alone

Lean `v4.37.0` formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 instance` [`IMP-06`],
strictly anti-`IMP-12`):
- **Block 0 (`_lc52`)**: `ε = 1 / 96` *abc* engine (`19 < K (1 / 96)`, power elimination,
  Euler-*abc*, even-power sigma-*abc*, `q² + q + 1 = p^c` (`3 ≤ c`) ⇒ `q < K⁴`, and `ω(d) ≤ 2` split).
- **Block 1 (`alpha_ge_five_omega_le_one_p_pow_bound`)**: `ω(d) ≤ 1` ⇒ `ω(d) = 1 ∧ p^α < max(K(1/96),1)^17`.
- **Block 2 (`lock_c_alpha_ge_five_omega_le_two_p_pow_bound`)**: Exhaustive closure of `ω(d) ≤ 2`
  (`sB = 1` ⇒ `^17`, `2 ≤ e₂` ⇒ `^27`, `e₂ = 1 ∧ α = 5` [all `e₁ ≥ 1`] ⇒ `^19`/`^18`,
  `e₂ = 1 ∧ 9 ≤ α ∧ 2 ≤ e₁` ⇒ `^13`, `e₂ = 1 ∧ 9 ≤ α ∧ e₁ = 1` ⇒ `^19`), giving the sharp
  master record `(P.p : ℝ) ^ P.α < (max (K (1 / 96)) 1) ^ 27`.
- **Block 3**: Effective global closure `n < B(K)`, `ResLockCAlphaGe5` upgrade to `3 ≤ ω(d)`,
  and certified anti-spoof filter on `descartesSpoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Shared *abc* (`ε = 1 / 96`) & Structural Helpers (`_lc52`) -/

private theorem rad_le_of_dvd_pow_lc52 {a M k : ℕ} (hM : 0 < M) (hd : a ∣ M ^ k) : radical a ≤ M :=
  radical_le_of_primeFactors_dvd hM fun _ hr ↦
    (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd)

private theorem abc96_pow_of_rad_le_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (heq : a + b = c) (hcop : Nat.Coprime a b)
    (hR : radical (a * b * c) ≤ R) : (c : ℝ) ^ 96 < K (1 / 96) ^ 96 * (R : ℝ) ^ 97 := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have h1 : (c : ℝ) < K (1 / 96) * (R : ℝ) ^ ((97 : ℝ) / 96) :=
    lt_of_lt_of_le (hK a b c ha hb heq hcop) (mul_le_mul_of_nonneg_left
      (by rw [show (1 : ℝ) + 1 / 96 = 97 / 96 by norm_num]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR) (by norm_num)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ h1 (Nat.cast_nonneg c) (by decide : 96 ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ ((97 : ℝ) / 96)) 96, ← Real.rpow_mul (Nat.cast_nonneg R),
    show ((97 : ℝ) / 96) * ((96 : ℕ) : ℝ) = ((97 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  exact hpow

private theorem nineteen_lt_K_96_lc52 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (19 : ℝ) < K (1 / 96) := by
  have hpow := abc96_pow_of_rad_le_lc52 hABC (a := 1) (b := 4374) (c := 4375) (R := 210)
    (by decide) (by decide) (by decide) (Nat.coprime_one_left 4374)
    (rad_le_of_dvd_pow_lc52 (M := 210) (k := 7) (by decide) (by decide))
  exact lt_of_pow_lt_pow_left₀ 96 (hABC (1 / 96) (by norm_num)).1.le
    (lt_of_mul_lt_mul_right (lt_trans (by norm_num : (19 : ℝ) ^ 96 * (210 : ℝ) ^ 97 < ((4375 : ℕ) : ℝ) ^ 96) hpow)
      (by positivity))

private theorem const_mul_K_pow_lt_lc52 {K c : ℝ} (h19 : (19 : ℝ) < K) {a b e : ℕ}
    (he : 0 < e) (hc : c ^ a < (19 : ℝ) ^ e) : c ^ a * K ^ b < K ^ (e + b) := by
  rw [pow_add]
  exact mul_lt_mul_of_pos_right (lt_trans hc (pow_lt_pow_left₀ h19 (by norm_num) he.ne')) (pow_pos (by linarith) b)

private theorem elim_pow_lc52 {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y) {a b c d : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hsub : d * b ≤ a * c)
    (h1 : x ^ a < A * y ^ b) (h2 : y ^ c < B * x ^ d) : x ^ (a * c - d * b) < A ^ c * B ^ b := by
  have hA : 0 < A := pos_of_mul_pos_left (lt_trans (pow_pos hx a) h1) (by positivity)
  refine lt_of_mul_lt_mul_right (a := x ^ (d * b)) ?_ (by positivity)
  calc x ^ (a * c - d * b) * x ^ (d * b) = (x ^ a) ^ c := by rw [← pow_add, Nat.sub_add_cancel hsub, pow_mul]
    _ < (A * y ^ b) ^ c := pow_lt_pow_left₀ h1 (by positivity) hc.ne'
    _ = A ^ c * (y ^ c) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b c]
    _ < A ^ c * (B * x ^ d) ^ b := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2 (by positivity) hb.ne') (pow_pos hA c)
    _ = (A ^ c * B ^ b) * x ^ (d * b) := by rw [mul_pow, ← pow_mul]; ring

private theorem p_pow_alpha_lt_of_scaled_lc52 {p K : ℝ} (hp : 1 ≤ p) (hK : 1 < K)
    {α A B C D : ℕ} (h : p ^ A < K ^ B) (hCA : C * α ≤ A) (hBD : B < C * D) : p ^ α < K ^ D :=
  lt_of_pow_lt_pow_left₀ C (by positivity) <| by
    calc (p ^ α) ^ C = p ^ (C * α) := by rw [← pow_mul, mul_comm]
      _ ≤ p ^ A := pow_le_pow_right₀ hp hCA
      _ < K ^ B := h
      _ < K ^ (C * D) := pow_lt_pow_right₀ hK hBD
      _ = (K ^ D) ^ C := by rw [← pow_mul, mul_comm]

private theorem euler_abc_96_s_bound_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (P.p : ℝ) ^ (95 * P.α - 196) < K (1 / 96) ^ 192 * (P.s : ℝ) ^ 97 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hR_pos : 0 < (P.p - 1) * P.s * P.v * P.p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hs_pos) P.hv_pos) P.hp_prime.pos
  have hrad : radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) ≤ (P.p - 1) * P.s * P.v * P.p := by
    refine rad_le_of_dvd_pow_lc52 (k := P.α + 1) hR_pos ?_
    have h2 : 2 * (P.p - 1) ∣ (P.p - 1) ^ (P.α + 1) := dvd_trans
      (by rw [sq]; exact Nat.mul_dvd_mul_right (by have := P.hp4; omega : 2 ∣ P.p - 1) (P.p - 1)) (pow_dvd_pow _ (by omega))
    rw [mul_pow, mul_pow, mul_pow, show 1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) =
      (2 * (P.p - 1)) * P.s * P.v ^ 2 * P.p ^ (P.α + 1) by ring]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h2 (dvd_pow_self P.s (by omega))) (pow_dvd_pow P.v (by omega))) dvd_rfl
  have h1 : (P.p : ℝ) ^ (96 * (P.α + 1)) < K (1 / 96) ^ 96 * (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ 97 := by
    simpa only [Nat.cast_pow, ← pow_mul, mul_comm] using abc96_pow_of_rad_le_lc52 hABC Nat.zero_lt_one
      (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))) heq (Nat.coprime_one_left _) hrad
  have h2 : (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ 2 < (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4) := by
    have hpsv : (P.p - 1) * P.s * P.v ^ 2 < P.p ^ (P.α + 1) := by
      have : 2 * ((P.p - 1) * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by linarith
      omega
    exact_mod_cast (calc ((P.p - 1) * P.s * P.v * P.p) ^ 2 = ((P.p - 1) * P.s * P.v ^ 2 * (P.p - 1)) * (P.s * P.p ^ 2) := by ring
      _ < (P.p ^ (P.α + 1) * P.p) * (P.s * P.p ^ 2) := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hpsv (by omega)) (Nat.mul_pos P.hs_pos (pow_pos P.hp_prime.pos 2))
      _ = P.s * P.p ^ (P.α + 4) := by rw [show P.α + 4 = (P.α + 1) + 1 + 2 by omega, pow_add, pow_add, pow_one]; ring)
  simpa only [show 96 * (P.α + 1) * 2 - (P.α + 4) * 97 = 95 * P.α - 196 by omega, ← pow_mul] using
    elim_pow_lc52 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hR_pos) (by decide) (by decide) (by omega) h1 h2

private theorem sigma_even_abc_96_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q e R : ℕ} (hq : q.Prime) (he : 1 ≤ e) (hR_pos : 0 < R)
    (hR : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ R) :
    (q : ℝ) ^ (192 * e - 98) < K (1 / 96) ^ 96 * (R : ℝ) ^ 97 := by
  have hq2 := hq.two_le
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]; exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * R := by
    refine le_trans (b := (q - 1) * q * R)
      (radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hq.pos) hR_pos) fun r hr ↦ ?_)
      (Nat.mul_le_mul_right R (by rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)))
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1) := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp hrd with h1 | hqp
    · rcases hrp.dvd_mul.mp h1 with hq1 | hσ
      · exact dvd_trans hq1 ⟨q * R, by ring⟩
      · exact dvd_trans (hR r (Nat.mem_primeFactors.mpr ⟨hrp, hσ, hσ_pos.ne'⟩)) ⟨(q - 1) * q, by ring⟩
    · exact dvd_trans (hrp.dvd_of_dvd_pow hqp) ⟨(q - 1) * R, by ring⟩
  refine lt_of_mul_lt_mul_right (a := (q : ℝ) ^ 194) ?_ (by positivity)
  calc (q : ℝ) ^ (192 * e - 98) * (q : ℝ) ^ 194 = ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ 96 := by
        rw [← pow_add, show 192 * e - 98 + 194 = (2 * e + 1) * 96 by omega, Nat.cast_pow, ← pow_mul]
    _ < K (1 / 96) ^ 96 * ((q ^ 2 * R : ℕ) : ℝ) ^ 97 :=
        abc96_pow_of_rad_le_lc52 hABC Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos)
          (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad
    _ = K (1 / 96) ^ 96 * (R : ℝ) ^ 97 * (q : ℝ) ^ 194 := by push_cast; rw [mul_pow, ← pow_mul]; ring

private theorem sigma_sq_eq_phi3_lc52 {q : ℕ} (hq : q.Prime) : σ 1 (q ^ (2 * 1)) = q ^ 2 + q + 1 := by
  rw [mul_one, sigma_one_prime_pow hq 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem phi3_eq_prime_pow_ge3_abc_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q p c : ℕ} (hq : q.Prime) (hp : p.Prime) (hc3 : 3 ≤ c) (hEq : q ^ 2 + q + 1 = p ^ c) :
    (q : ℝ) < K (1 / 96) ^ 4 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC
  have hR : ∀ r ∈ (σ 1 (q ^ (2 * 1))).primeFactors, r ∣ p := fun r hr ↦ by
    rw [sigma_sq_eq_phi3_lc52 hq, hEq] at hr
    exact (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
  have hq94 : (q : ℝ) ^ 94 < K (1 / 96) ^ 96 * (p : ℝ) ^ 97 := by
    simpa only [show 192 * 1 - 98 = 94 by decide] using sigma_even_abc_96_lc52 hABC hq le_rfl hp.pos hR
  have hp3 : (p : ℝ) ^ 3 < (2 : ℝ) * (q : ℝ) ^ 2 := by
    have hq2 := hq.two_le
    exact_mod_cast (calc p ^ 3 ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc3
      _ = q ^ 2 + q + 1 := hEq.symm
      _ < 2 * q ^ 2 := by nlinarith)
  have h88 : (q : ℝ) ^ 88 < (2 : ℝ) ^ 97 * K (1 / 96) ^ 288 :=
    lt_of_lt_of_eq (elim_pow_lc52 (by exact_mod_cast hq.pos) (by exact_mod_cast hp.pos) (by decide) (by decide) (by decide) hq94 hp3) (by ring)
  exact lt_of_pow_lt_pow_left₀ 88 (by positivity) <| lt_trans
    (lt_trans h88 (const_mul_K_pow_lt_lc52 h19 (by decide) (by norm_num : (2 : ℝ) ^ 97 < (19 : ℝ) ^ 25)))
    (by rw [← pow_mul]; exact pow_lt_pow_right₀ (by linarith) (by decide))

private theorem p_pow_lt_of_q2_lt_K4_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hlt : q₁ < q₂) (hs_eq : P.s = q₁ * q₂) (hq2_lt : (q₂ : ℝ) < K (1 / 96) ^ 4) :
    (P.p : ℝ) ^ P.α < K (1 / 96) ^ 27 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC
  have hs_lt : (P.s : ℝ) < K (1 / 96) ^ 8 := by
    rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) by exact_mod_cast hs_eq]
    exact lt_of_lt_of_eq (lt_trans (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by exact_mod_cast (by omega : 0 < q₂)))
      (mul_lt_mul'' hq2_lt hq2_lt (by positivity) (by positivity))) (by ring)
  have h968 : (P.p : ℝ) ^ (95 * P.α - 196) < K (1 / 96) ^ 968 := lt_of_lt_of_eq (lt_trans
    (euler_abc_96_s_bound_lc52 hABC P hα5) (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hs_lt (by positivity) (by decide : 97 ≠ 0)) (by positivity))) (by ring)
  exact p_pow_alpha_lt_of_scaled_lc52 (by exact_mod_cast P.hp_prime.one_le) (by linarith) (C := 55) (D := 27) h968 (by omega) (by decide)

private theorem prime_of_squarefree_omega_one_lc52 {t : ℕ} (ht : 0 < t) (hsf : Squarefree t) (hω : omega t = 1) : t.Prime := by
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hω
  have hq_mem : q ∈ t.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hfac1 : t.factorization q = 1 := by
    have hge1 := (hq_pr.dvd_iff_one_le_factorization ht.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    have hle1 : t.factorization q ≤ 1 := by
      by_contra hgt; exact hq_pr.ne_one (Nat.isUnit_iff.mp (hsf q (by
        rw [← sq]; exact dvd_trans (pow_dvd_pow q (by omega : 2 ≤ t.factorization q)) (Nat.ordProj_dvd t q))))
    omega
  have ht_eq : t = q := by
    calc t = ∏ r ∈ t.primeFactors, r ^ t.factorization r := by rw [← Nat.support_factorization t]; exact (Nat.prod_factorization_pow_eq_self ht.ne').symm
      _ = q := by rw [hq_pf, Finset.prod_singleton, hfac1, pow_one]
  exact ht_eq ▸ hq_pr

private theorem sB_one_or_two_primes_lc52 {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hω2 : omega P.index ≤ 2) :
    1 ≤ omega P.index ∧ ((∃ y : ℕ, 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * 1 * y ^ 2) ∨
     (omega P.index = 2 ∧ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ q₁ < q₂ ∧
       P.s = q₁ * q₂ ∧ P.index.primeFactors = {q₁, q₂})) := by
  obtain ⟨_, _, _, _, sA, sB, _, y, hsA_pos, hsB_pos, _, hy_pos, hsA_sf, hsB_sf, hsA_odd, hsB_odd, _, _, hcop_sAB, _, hs_eq, _, _, hB_fac, _, _, _, _, _, hsA_ω1, _⟩ :=
    alpha_ge_five_cyclotomic_half_factorization n P hα5
  have hsub_s : P.s.primeFactors ⊆ P.index.primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right P.s (P.u ^ 2)) (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'
  have hωs_eq : omega P.s = omega sA + omega sB := by
    unfold omega; rw [hs_eq, Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop_sAB)]
  have hωs_le : omega P.s ≤ omega P.index := Finset.card_le_card hsub_s
  refine ⟨by omega, ?_⟩
  by_cases hsB1 : sB = 1
  · exact Or.inl ⟨y, hy_pos, hsB1 ▸ hB_fac⟩
  · right
    have hsB_ω1 : 1 ≤ omega sB := by
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hsB1; exact Finset.card_pos.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, hsB_pos.ne'⟩⟩
    have hsA_pr := prime_of_squarefree_omega_one_lc52 hsA_pos hsA_sf (by omega)
    have hsB_pr := prime_of_squarefree_omega_one_lc52 hsB_pos hsB_sf (by omega)
    have hsAB_ne : sA ≠ sB := fun h ↦ hsA_pr.not_dvd_one (hcop_sAB.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ dvd_rfl))
    have hd_pf_AB : P.index.primeFactors = {sA, sB} := by
      have hωs2 : omega P.s = 2 := by omega
      rw [(Finset.eq_of_subset_of_card_le hsub_s (by unfold omega at hωs2 hω2; omega)).symm, hs_eq,
        Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', hsA_pr.primeFactors, hsB_pr.primeFactors]
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    refine ⟨by omega, ?_⟩
    rcases lt_or_gt_of_ne hsAB_ne with h | h
    · exact ⟨sA, sB, hsA_pr, hsB_pr, hsA_odd, hsB_odd, h, hs_eq, hd_pf_AB⟩
    · exact ⟨sB, sA, hsB_pr, hsA_pr, hsB_odd, hsA_odd, h, hs_eq.trans (mul_comm _ _), hd_pf_AB.trans (Finset.pair_comm _ _)⟩

private theorem sigma_prime_pow_factor_two_lc52 {n q r : ℕ} (P : OddPerfectParams n)
    (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) (hs_eq : P.s = q * r) (hd_pf : P.index.primeFactors = {q, r}) :
    let e := P.m.factorization q; let er := P.m.factorization r; let S := σ 1 (q ^ (2 * e))
    1 ≤ e ∧ 1 ≤ er ∧ P.p ≠ q ∧ P.p ≠ r ∧
    S = P.p ^ (S.factorization P.p) * r ^ (S.factorization r) ∧
    S.factorization r ≤ 2 * er - 1 ∧ (∀ ℓ ∈ S.primeFactors, ℓ ∣ P.p * r) := by
  intro e er S
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_m : q ∣ P.m := dvd_trans (hs_eq ▸ dvd_mul_right q r) ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩
  have hr_m : r ∣ P.m := dvd_trans (hs_eq ▸ dvd_mul_left r q) ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩
  have hp_ne_q : P.p ≠ q := fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hq_m))
  have hp_ne_r : P.p ≠ r := fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hr_m))
  have hS_pos : 0 < S := by
    dsimp only [S]; rw [sigma_one_prime_pow hq]; exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hS_dvd : S ∣ P.p ^ P.α * P.index := by
    have hm2 : q ^ (2 * e) * (ordCompl[q] P.m) ^ 2 = P.m ^ 2 := by rw [← mul_comm e 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
    rw [← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
      ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq hm_pos.ne').pow _ _)]
    exact dvd_mul_right S _
  have hcop_qS : Nat.Coprime q S := hq.coprime_iff_not_dvd.mpr fun hqS ↦ hq.not_dvd_one
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right hqS (q - 1))).mp ((one_add_pred_mul_sigma_one_prime_pow hq (2 * e)).symm ▸ dvd_pow_self q (by omega)))
  have hS_sub : S.primeFactors ⊆ {P.p, r} := fun ℓ hℓ ↦ by
    have hℓp := Nat.prime_of_mem_primeFactors hℓ; have hℓS := Nat.dvd_of_mem_primeFactors hℓ
    have hℓ_ne_q : ℓ ≠ q := fun h ↦ hq.not_dvd_one (hcop_qS.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hℓS))
    rcases hℓp.dvd_mul.mp (dvd_trans hℓS hS_dvd) with hℓ_p | hℓ_d
    · rw [(Nat.prime_dvd_prime_iff_eq hℓp P.hp_prime).mp (hℓp.dvd_of_dvd_pow hℓ_p)]; exact Finset.mem_insert_self P.p {r}
    · have hmem : ℓ ∈ ({q, r} : Finset ℕ) := hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hℓp, hℓ_d, hd_pos.ne'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; exact Or.inr (hmem.resolve_left hℓ_ne_q)
  have hS_eq : S = P.p ^ S.factorization P.p * r ^ S.factorization r := by
    rw [← Finset.prod_pair (f := fun ℓ ↦ ℓ ^ S.factorization ℓ) hp_ne_r,
      ← Finset.prod_subset (by rwa [Nat.support_factorization] : S.factorization.support ⊆ {P.p, r})
        (fun ℓ _ hℓ ↦ by rw [Finsupp.notMem_support_iff.mp hℓ, pow_zero])]
    exact (Nat.prod_factorization_pow_eq_self hS_pos.ne').symm
  have hb_le : S.factorization r ≤ 2 * er - 1 := by
    have hle_d := (hr.pow_dvd_iff_le_factorization hd_pos.ne').mp
      ((((Nat.coprime_primes hr P.hp_prime).mpr hp_ne_r.symm).pow _ _).dvd_of_dvd_mul_left (dvd_trans (Nat.ordProj_dvd S r) hS_dvd))
    have hs_fac : P.s.factorization r = 1 := by
      rw [hs_eq, Nat.factorization_mul hq.pos.ne' hr.pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hr hq).not.mpr hne.symm), hr.factorization_self, zero_add]
    have hd_fac : P.index.factorization r = 1 + 2 * P.u.factorization r := by
      dsimp only [OddPerfectParams.index]; rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul, hs_fac]
    have hm_fac : er = 1 + P.u.factorization r + P.v.factorization r := by
      dsimp only [er, OddPerfectParams.m]; rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply, Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, hs_fac]
    omega
  refine ⟨(hq.dvd_iff_one_le_factorization hm_pos.ne').mp hq_m, (hr.dvd_iff_one_le_factorization hm_pos.ne').mp hr_m, hp_ne_q, hp_ne_r, hS_eq, hb_le, fun ℓ hℓ ↦ ?_⟩
  have hmem := hS_sub hℓ; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hℓp | hℓr
  · rw [hℓp]; exact dvd_mul_right P.p r
  · rw [hℓr]; exact dvd_mul_left r P.p

private theorem sB_eq_one_p_pow_bound_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n y : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hy : 0 < y)
    (hB : P.p ^ ((P.α + 1) / 2) + 1 = 2 * 1 * y ^ 2) : (P.p : ℝ) ^ P.α < K (1 / 96) ^ 17 := by
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h19 := nineteen_lt_K_96_lc52 K hABC
  have hrad : radical (1 * P.p ^ k * (2 * y ^ 2)) ≤ 2 * P.p * y := by
    refine rad_le_of_dvd_pow_lc52 (k := k) (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hy) ?_
    rw [mul_pow, mul_pow, show 1 * P.p ^ k * (2 * y ^ 2) = 2 * P.p ^ k * y ^ 2 by ring]
    exact mul_dvd_mul (mul_dvd_mul (dvd_pow_self 2 (by omega)) dvd_rfl) (pow_dvd_pow y (by omega))
  have h1 : (P.p : ℝ) ^ (96 * k) < (K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 * (P.p : ℝ) ^ 97) * (y : ℝ) ^ 97 := by
    calc (P.p : ℝ) ^ (96 * k) = ((P.p : ℝ) ^ k) ^ 96 := by rw [← pow_mul, mul_comm]
      _ < ((2 * y ^ 2 : ℕ) : ℝ) ^ 96 := pow_lt_pow_left₀ (by exact_mod_cast (by omega : P.p ^ k < 2 * y ^ 2)) (by positivity) (by decide : 96 ≠ 0)
      _ < K (1 / 96) ^ 96 * ((2 * P.p * y : ℕ) : ℝ) ^ 97 := abc96_pow_of_rad_le_lc52 hABC Nat.zero_lt_one (pow_pos P.hp_prime.pos k) (by omega) (Nat.coprime_one_left _) hrad
      _ = (K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 * (P.p : ℝ) ^ 97) * (y : ℝ) ^ 97 := by push_cast; ring
  have h2 : (y : ℝ) ^ 2 < (1 : ℝ) * (P.p : ℝ) ^ k := by
    have : 1 < P.p ^ k := one_lt_pow₀ (by omega) (by omega); rw [one_mul]; exact_mod_cast (by omega : y ^ 2 < P.p ^ k)
  have hred : (P.p : ℝ) ^ (95 * k - 194) < K (1 / 96) ^ 241 := by
    have hmul : (P.p : ℝ) ^ (95 * k - 194) * (P.p : ℝ) ^ 194 < ((2 : ℝ) ^ 194 * K (1 / 96) ^ 192) * (P.p : ℝ) ^ 194 := by
      rw [← pow_add, show 95 * k - 194 + 194 = 96 * k * 2 - k * 97 by omega]
      exact lt_of_lt_of_eq (elim_pow_lc52 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hy) (by decide) (by decide) (by omega) h1 h2) (by ring)
    exact lt_trans (lt_of_mul_lt_mul_right hmul (by positivity))
      (const_mul_K_pow_lt_lc52 h19 (by decide) (by norm_num : (2 : ℝ) ^ 194 < (19 : ℝ) ^ 49))
  exact p_pow_alpha_lt_of_scaled_lc52 (by exact_mod_cast P.hp_prime.one_le) (by linarith) (C := 15) (D := 17) hred (by omega) (by decide)

/-! ### Block 1 — Closure of `ω(d) ≤ 1` (`5 ≤ P.α`) -/

/-- **[Block 1 — `ω(d) ≤ 1` Closure under `EffectiveABC` Alone]**:
For every odd perfect number with `5 ≤ P.α` and `omega P.index ≤ 1`, necessarily `omega P.index = 1`
(since `sA ≠ 1` by Ljunggren's theorem) and `(P.p : ℝ) ^ P.α < (max (K (1 / 96)) 1) ^ 17`. -/
theorem alpha_ge_five_omega_le_one_p_pow_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hω1 : omega P.index ≤ 1) :
    omega P.index = 1 ∧ (P.p : ℝ) ^ P.α < (max (K (1 / 96)) 1) ^ 17 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC
  have hmax : max (K (1 / 96)) 1 = K (1 / 96) := max_eq_left (by linarith)
  rcases sB_one_or_two_primes_lc52 P hα5 (by omega) with ⟨hge1, ⟨y, hy, hB⟩ | ⟨h2, _⟩⟩
  · exact ⟨by omega, hmax.symm ▸ sB_eq_one_p_pow_bound_lc52 hABC P hα5 hy hB⟩
  · omega

/-! ### Block 2 — Complete Closure of `ω(d) ≤ 2` (`p ^ α < K (1 / 96) ^ 27`) -/

private theorem regime23_bounds_lc52 {K : ℝ → ℝ}
    {p q₁ q₂ : ℝ} {α : ℕ} (hp : 1 ≤ p) (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hlt : q₁ < q₂)
    (hK : 1 < K (1 / 96)) (hEu : p ^ (95 * α - 196) < K (1 / 96) ^ 192 * (q₁ * q₂) ^ 97) :
    (5 ≤ α → q₁ ^ 94 < (K (1 / 96) ^ 96 * p ^ 97) * q₂ ^ 97 →
      q₂ ^ 286 < (K (1 / 96) ^ 96 * p ^ 97) * q₁ ^ 97 → p ^ α < K (1 / 96) ^ 27) ∧
    (9 ≤ α → q₁ ^ 286 < (K (1 / 96) ^ 96 * p ^ 97) * q₂ ^ 97 →
      q₂ ^ 94 < (K (1 / 96) ^ 96 * p ^ 97) * q₁ ^ 97 → p ^ α < K (1 / 96) ^ 27) := by
  refine ⟨fun hα5 hE1 hE2 ↦ ?_, fun hα9 hE1 hE2 ↦ ?_⟩
  · have hq2_bd : q₂ ^ 17475 < K (1 / 96) ^ 18336 * p ^ 18527 :=
      lt_of_lt_of_eq (elim_pow_lc52 hq2 hq1 (by decide) (by decide) (by decide) hE2 hE1) (by ring)
    have hEu2 : p ^ (95 * α - 196) < K (1 / 96) ^ 192 * q₂ ^ 194 :=
      lt_of_lt_of_eq (lt_trans hEu (mul_lt_mul_of_pos_left (pow_lt_pow_left₀
        (by rw [sq]; exact mul_lt_mul_of_pos_right hlt hq2 : q₁ * q₂ < q₂ ^ 2) (by positivity) (by decide : 97 ≠ 0))
        (by positivity))) (by rw [← pow_mul])
    have hp_bd : p ^ ((95 * α - 196) * 17475 - 18527 * 194) < K (1 / 96) ^ 6912384 := by
      simpa only [← pow_mul, ← pow_add] using elim_pow_lc52 (by linarith) hq2 (by decide) (by decide) (by omega) hEu2 hq2_bd
    exact p_pow_alpha_lt_of_scaled_lc52 hp hK (C := 256015) (D := 27) hp_bd (by omega) (by decide)
  · have hq1_bd : q₁ ^ 17475 < K (1 / 96) ^ 18336 * p ^ 18527 :=
      lt_of_lt_of_eq (elim_pow_lc52 hq1 hq2 (by decide) (by decide) (by decide) hE1 hE2) (by ring)
    have hq2_bd : q₂ ^ 17475 < K (1 / 96) ^ 36768 * p ^ 37151 :=
      lt_of_lt_of_eq (elim_pow_lc52 hq2 hq1 (by decide) (by decide) (by decide) hE2 hE1) (by ring)
    have hprod : (q₁ * q₂) ^ 17475 < K (1 / 96) ^ 55104 * p ^ 55678 := by
      rw [mul_pow]; exact lt_of_lt_of_eq (mul_lt_mul'' hq1_bd hq2_bd (by positivity) (by positivity)) (by ring)
    have hp_bd : p ^ ((95 * α - 196) * 17475 - 55678 * 97) < K (1 / 96) ^ 8700288 := by
      simpa only [← pow_mul, ← pow_add] using elim_pow_lc52 (by linarith) (mul_pos hq1 hq2) (by decide) (by decide) (by omega) hEu hprod
    exact p_pow_alpha_lt_of_scaled_lc52 hp hK (C := 679473) (D := 27) hp_bd (by omega) (by decide)

private theorem alpha5_e2_one_bound_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ c₂ b₂ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq2_odd : Odd q₂) (hlt : q₁ < q₂)
    (hs_eq : P.s = q₁ * q₂) (hcop_pq2 : Nat.Coprime P.p q₂)
    (hEq2 : q₂ ^ 2 + q₂ + 1 = P.p ^ c₂ * q₁ ^ b₂) : (P.p : ℝ) ^ P.α < K (1 / 96) ^ 27 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC; have hK_pos : 0 < K (1 / 96) := by linarith
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  rcases Nat.eq_zero_or_pos c₂ with rfl | hc2_pos
  · rw [pow_zero, one_mul] at hEq2
    rcases (by omega : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 ∨ 3 ≤ b₂) with rfl | rfl | rfl | hb3
    · nlinarith
    · rw [pow_one] at hEq2; nlinarith
    · rcases le_or_gt q₁ q₂ with h | h <;> nlinarith
    · exact p_pow_lt_of_q2_lt_K4_lc52 hABC P (by omega) hlt hs_eq (phi3_eq_prime_pow_ge3_abc_lc52 hABC hq2 hq1 hb3 hEq2)
  · have hp_dvd : P.p ∣ q₂ ^ 2 + q₂ + 1 := hEq2 ▸ dvd_mul_of_dvd_left (dvd_pow_self P.p hc2_pos.ne') _
    have hσ5_prod : 2 * P.s * P.v ^ 2 = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
      rw [← P.hsigma_p, hα5, sigma_one_prime_pow P.hp_prime 5]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      zify [show P.p ≤ P.p ^ 2 by nlinarith]; ring
    have hq2_prod : q₂ ∣ (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) :=
      hσ5_prod ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hs_eq ▸ dvd_mul_left q₂ q₁) 2) (P.v ^ 2)
    have hrec_v := reciprocal_phi3_vieta_jumping_pure_nat (by omega) hq2.pos hcop_pq2 hp_dvd
    have hq2_lt_5p : q₂ < 5 * P.p := by
      rcases hq2.dvd_mul.mp hq2_prod with h12 | h3
      · rcases hq2.dvd_mul.mp h12 with h1 | h2
        · exfalso
          have h1' : q₂ ∣ (P.p + 1) / 2 := (hq2.coprime_iff_not_dvd.mpr fun h2d ↦ by
            have := Nat.le_of_dvd (by decide : 0 < 2) h2d; have := hq1.two_le; omega).dvd_of_dvd_mul_left
            (by rw [show 2 * ((P.p + 1) / 2) = P.p + 1 by have := P.hp4; omega]; exact h1)
          exact (odd_div_half_add_one_and_sub_one_phi3_reciprocity P.p q₂
            (Nat.odd_iff.mpr (by have := P.hp4; omega)) hp5 hq2_odd (by have := hq1.two_le; omega)).1 h1' hp_dvd
        · have := (hrec_v.2 h2).2.1 (by omega); omega
      · exact (hrec_v.1 h3).2.1 (by omega)
    have hs_lt : (P.s : ℝ) < (25 : ℝ) * (P.p : ℝ) ^ 2 := by
      exact_mod_cast (calc P.s = q₁ * q₂ := hs_eq
        _ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right hlt hq2.pos
        _ < (5 * P.p) * (5 * P.p) := Nat.mul_lt_mul'' hq2_lt_5p hq2_lt_5p
        _ = 25 * P.p ^ 2 := by ring)
    have hEu := euler_abc_96_s_bound_lc52 hABC P (by omega); rw [hα5] at hEu ⊢
    have hEu' : (P.p : ℝ) ^ 85 * (P.p : ℝ) ^ 194 < ((25 : ℝ) ^ 97 * K (1 / 96) ^ 192) * (P.p : ℝ) ^ 194 := by
      rw [← pow_add]
      exact lt_of_lt_of_eq (lt_trans hEu (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hs_lt (by positivity) (by decide : 97 ≠ 0)) (pow_pos hK_pos 192))) (by rw [mul_pow, ← pow_mul]; ring)
    have h85 : (P.p : ℝ) ^ 85 < K (1 / 96) ^ 314 :=
      lt_trans (lt_of_mul_lt_mul_right hEu' (by positivity))
        (const_mul_K_pow_lt_lc52 h19 (by decide) (by norm_num : (25 : ℝ) ^ 97 < (19 : ℝ) ^ 122))
    exact p_pow_alpha_lt_of_scaled_lc52 (by exact_mod_cast P.hp_prime.one_le) (by linarith) (C := 17) (D := 27) h85 (by decide) (by decide)

private theorem alpha_ge9_e1_e2_one_bound_lc52 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ c₁ b₁ c₂ b₂ : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq1_ge3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hs_eq : P.s = q₁ * q₂)
    (hEq1 : q₁ ^ 2 + q₁ + 1 = P.p ^ c₁ * q₂ ^ b₁) (hb1 : b₁ ≤ 1)
    (hEq2 : q₂ ^ 2 + q₂ + 1 = P.p ^ c₂ * q₁ ^ b₂) (hb2 : b₂ ≤ 1)
    (hE2 : (q₂ : ℝ) ^ 94 < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (q₁ : ℝ) ^ 97) :
    (P.p : ℝ) ^ P.α < K (1 / 96) ^ 27 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC
  have hK : 1 < K (1 / 96) := by linarith
  have hKpos : 0 < K (1 / 96) := by linarith
  have hp1 : (1 : ℝ) ≤ P.p := by exact_mod_cast P.hp_prime.one_le
  have hppos : (0 : ℝ) < P.p := by exact_mod_cast P.hp_prime.pos
  have hq2_r : (0 : ℝ) < q₂ := by exact_mod_cast hq2.pos
  have hEu := euler_abc_96_s_bound_lc52 hABC P (by omega)
  have hs_cast : (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hs_eq
  rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
  · rw [pow_zero, mul_one] at hEq2
    rcases (by omega : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 ∨ 3 ≤ c₂) with rfl | rfl | rfl | hc2
    · nlinarith
    · rw [pow_one] at hEq2
      have hstep : (P.p : ℝ) ^ (95 * P.α - 293) * (P.p : ℝ) ^ 97 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 97 := by
        rw [← pow_add, show 95 * P.α - 293 + 97 = 95 * P.α - 196 by omega]
        exact lt_trans hEu (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by exact_mod_cast (show P.s < P.p by rw [hs_eq]; nlinarith)) (by positivity) (by decide : 97 ≠ 0)) (pow_pos hKpos 192))
      exact p_pow_alpha_lt_of_scaled_lc52 hp1 hK (C := 36) (D := 27) (lt_of_mul_lt_mul_right hstep (by positivity)) (by omega) (by decide)
    · rcases le_or_gt P.p q₂ with h | h <;> nlinarith
    · exact p_pow_lt_of_q2_lt_K4_lc52 hABC P (by omega) hlt hs_eq (phi3_eq_prime_pow_ge3_abc_lc52 hABC hq2 P.hp_prime hc2 hEq2)
  · rw [pow_one] at hEq2
    rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl
    · rw [pow_zero, mul_one] at hEq1
      rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 ∨ 3 ≤ c₁) with rfl | rfl | rfl | hc1
      · nlinarith
      · rw [pow_one] at hEq1; have hq1_sq : (q₁ : ℝ) ^ 2 < (P.p : ℝ) := by exact_mod_cast (by nlinarith : q₁ ^ 2 < P.p)
        have hq2_188 : (q₂ : ℝ) ^ 188 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 291 := by
          have hsq := lt_of_lt_of_eq (pow_lt_pow_left₀ hE2 (by positivity) (by decide : 2 ≠ 0))
            (by ring : ((K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (q₁ : ℝ) ^ 97) ^ 2 = (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 194) * ((q₁ : ℝ) ^ 2) ^ 97)
          rw [← pow_mul] at hsq
          exact lt_of_lt_of_eq (lt_trans hsq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_sq (by positivity) (by decide : 97 ≠ 0)) (by positivity))) (by ring)
        have hEu2' : (P.p : ℝ) ^ (190 * P.α - 489) < K (1 / 96) ^ 384 * (q₂ : ℝ) ^ 194 := by
          rw [hs_cast] at hEu; refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 97) ?_ (by positivity)
          have hsq := lt_of_lt_of_eq (pow_lt_pow_left₀ hEu (by positivity) (by decide : 2 ≠ 0))
            (by ring : (K (1 / 96) ^ 192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97) ^ 2 = (K (1 / 96) ^ 384 * (q₂ : ℝ) ^ 194) * ((q₁ : ℝ) ^ 2) ^ 97)
          rw [← pow_add, show 190 * P.α - 489 + 97 = (95 * P.α - 196) * 2 by omega, pow_mul]
          exact lt_trans hsq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_sq (by positivity) (by decide : 97 ≠ 0)) (by positivity))
        have hp_bd : (P.p : ℝ) ^ ((190 * P.α - 489) * 188 - 291 * 194) < K (1 / 96) ^ (384 * 188 + 192 * 194) := by
          simpa only [← pow_mul, ← pow_add] using elim_pow_lc52 hppos hq2_r (by decide) (by decide) (by omega) hEu2' hq2_188
        exact p_pow_alpha_lt_of_scaled_lc52 hp1 hK (C := 6042) (D := 27) hp_bd (by omega) (by decide)
      · rcases le_or_gt P.p q₁ with h | h <;> nlinarith
      · have hq1_lt := phi3_eq_prime_pow_ge3_abc_lc52 hABC hq1 P.hp_prime hc1 hEq1
        have hq2_94 : (q₂ : ℝ) ^ 94 < K (1 / 96) ^ 484 * (P.p : ℝ) ^ 97 := lt_of_lt_of_eq (lt_trans hE2
          (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide : 97 ≠ 0)) (by positivity))) (by ring)
        have hEu' : (P.p : ℝ) ^ (95 * P.α - 196) < K (1 / 96) ^ 580 * (q₂ : ℝ) ^ 97 := by
          rw [hs_cast] at hEu
          exact lt_of_lt_of_eq (lt_trans (lt_of_lt_of_eq hEu (by ring) : (P.p : ℝ) ^ (95 * P.α - 196) < (K (1 / 96) ^ 192 * (q₂ : ℝ) ^ 97) * (q₁ : ℝ) ^ 97)
            (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide : 97 ≠ 0)) (by positivity))) (by ring)
        have hp_bd : (P.p : ℝ) ^ ((95 * P.α - 196) * 94 - 97 * 97) < K (1 / 96) ^ 101468 := by
          simpa only [← pow_mul, ← pow_add] using elim_pow_lc52 hppos hq2_r (by decide) (by decide) (by omega) hEu' hq2_94
        exact p_pow_alpha_lt_of_scaled_lc52 hp1 hK (C := 5837) (D := 27) hp_bd (by omega) (by decide)
    · rw [pow_one] at hEq1
      have hv5 := ((reciprocal_phi3_vieta_jumping_pure_nat hq1.pos hq2.pos ((Nat.coprime_primes hq1 hq2).mpr hlt.ne) ⟨P.p ^ c₂, by linarith⟩).1 ⟨P.p ^ c₁, by linarith⟩).1
      have hlin1 : P.p ^ c₁ + q₂ + 1 = 5 * q₁ := Nat.eq_of_mul_eq_mul_left hq2.pos (by nlinarith)
      have hlin2 : P.p ^ c₂ + q₁ + 1 = 5 * q₂ := Nat.eq_of_mul_eq_mul_left hq1.pos (by nlinarith)
      rcases Nat.eq_zero_or_pos c₂ with rfl | hc2
      · rw [pow_zero, one_mul] at hEq2; nlinarith
      · rcases Nat.eq_zero_or_pos c₁ with rfl | hc1
        · rw [pow_zero, one_mul] at hEq1; rw [pow_zero] at hlin1
          have hq1_3 : q₁ = 3 := by nlinarith
          have h39 : (P.s : ℝ) < K (1 / 96) ^ 2 := by
            rw [show P.s = 39 by rw [hs_eq, hq1_3]; nlinarith]
            exact lt_trans (by norm_num : ((39 : ℕ) : ℝ) < (19 : ℝ) ^ 2) (pow_lt_pow_left₀ h19 (by norm_num) (by decide : 2 ≠ 0))
          have h386 : (P.p : ℝ) ^ (95 * P.α - 196) < K (1 / 96) ^ 386 := lt_of_lt_of_eq (lt_trans hEu
            (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h39 (by positivity) (by decide : 97 ≠ 0)) (pow_pos hKpos 192))) (by ring)
          exact p_pow_alpha_lt_of_scaled_lc52 hp1 hK (C := 55) (D := 27) h386 (by omega) (by decide)
        · exfalso
          have h1Z : (P.p : ℤ) ^ c₁ + q₂ + 1 = 5 * q₁ := by exact_mod_cast hlin1
          have h2Z : (P.p : ℤ) ^ c₂ + q₁ + 1 = 5 * q₂ := by exact_mod_cast hlin2
          have hp_c1 : (P.p : ℤ) ∣ (P.p : ℤ) ^ c₁ := dvd_pow_self _ hc1.ne'
          have hp_c2 : (P.p : ℤ) ∣ (P.p : ℤ) ^ c₂ := dvd_pow_self _ hc2.ne'
          have hcop_p6 : IsCoprime (P.p : ℤ) 6 := Int.isCoprime_iff_nat_coprime.mpr (P.hp_prime.coprime_iff_not_dvd.mpr fun h6 ↦ by
            have := Nat.le_of_dvd (by decide) h6; have := P.hp_prime.two_le; have := P.hp4
            have h5 : P.p = 5 := by omega
            rw [h5] at h6; revert h6; decide)
          have hp_diff : (P.p : ℤ) ∣ (q₁ : ℤ) - q₂ := hcop_p6.dvd_of_dvd_mul_left
            (by rw [show 6 * ((q₁ : ℤ) - q₂) = (P.p : ℤ) ^ c₁ - (P.p : ℤ) ^ c₂ by linarith]; exact dvd_sub hp_c1 hp_c2)
          have hp_4q1 : (P.p : ℤ) ∣ 4 * (q₁ : ℤ) - 1 := by
            rw [show 4 * (q₁ : ℤ) - 1 = (P.p : ℤ) ^ c₂ + 5 * ((q₁ : ℤ) - q₂) by linarith]; exact dvd_add hp_c2 (dvd_mul_of_dvd_right hp_diff 5)
          have hp_21 : P.p ∣ 21 := Int.natCast_dvd_natCast.mp (by
            have hp_phi : (P.p : ℤ) ∣ (q₁ : ℤ) ^ 2 + q₁ + 1 := by rw [show (q₁ : ℤ) ^ 2 + q₁ + 1 = (P.p : ℤ) ^ c₁ * q₂ by exact_mod_cast hEq1]; exact dvd_mul_of_dvd_left hp_c1 _
            rw [show ((21 : ℕ) : ℤ) = 16 * ((q₁ : ℤ) ^ 2 + q₁ + 1) - (4 * (q₁ : ℤ) - 1) * (4 * (q₁ : ℤ) + 5) by push_cast; ring]
            exact dvd_sub (dvd_mul_of_dvd_right hp_phi 16) (dvd_mul_of_dvd_left hp_4q1 _))
          rcases P.hp_prime.dvd_mul.mp (show P.p ∣ 3 * 7 from hp_21) with h3 | h7
          · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime Nat.prime_three).mp h3; have := P.hp4; omega
          · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega

/-- **[Block 2 — Master Record `p ^ α < K (1 / 96) ^ 27` on `5 ≤ α ∧ ω(d) ≤ 2`]**
(0 `Poly = 0`, 100% under `EffectiveABCConjectureStmt K` alone):
Every odd perfect number with `5 ≤ P.α`, `P.p ^ P.α < P.m`, and `omega P.index ≤ 2` satisfies
`(P.p : ℝ) ^ P.α < (max (K (1 / 96)) 1) ^ 27`. -/
theorem lock_c_alpha_ge_five_omega_le_two_p_pow_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (_hodd : Odd n) (_hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (_hp_lt : P.p ^ P.α < P.m) (hω2 : omega P.index ≤ 2) :
    (P.p : ℝ) ^ P.α < (max (K (1 / 96)) 1) ^ 27 := by
  have h19 := nineteen_lt_K_96_lc52 K hABC; have hK : 1 < K (1 / 96) := by linarith
  rw [max_eq_left (by linarith)]
  rcases (sB_one_or_two_primes_lc52 P hα5 hω2).2 with ⟨y, hy, hB⟩ | ⟨_, q₁, q₂, hq1, hq2, hq1_odd, hq2_odd, hlt, hs_q1q2, hd_pf⟩
  · exact lt_trans (sB_eq_one_p_pow_bound_lc52 hABC P hα5 hy hB) (pow_lt_pow_right₀ hK (by decide : 17 < 27))
  · have hq1_ge3 : 3 ≤ q₁ := by have := hq1.two_le; have := Nat.odd_iff.mp hq1_odd; omega
    have hF1 := sigma_prime_pow_factor_two_lc52 P hq1 hq2 hlt.ne hs_q1q2 hd_pf
    have hF2 := sigma_prime_pow_factor_two_lc52 P hq2 hq1 hlt.ne' (hs_q1q2.trans (mul_comm q₁ q₂)) (by rw [hd_pf, Finset.pair_comm])
    dsimp only at hF1 hF2
    set e₁ := P.m.factorization q₁; set e₂ := P.m.factorization q₂
    have hE1_gen : (q₁ : ℝ) ^ (192 * e₁ - 98) < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (q₂ : ℝ) ^ 97 := by
      simpa only [Nat.cast_mul, mul_pow, mul_assoc] using
        sigma_even_abc_96_lc52 hABC hq1 hF1.1 (Nat.mul_pos P.hp_prime.pos hq2.pos) hF1.2.2.2.2.2.2
    have hE2_gen : (q₂ : ℝ) ^ (192 * e₂ - 98) < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (q₁ : ℝ) ^ 97 := by
      simpa only [Nat.cast_mul, mul_pow, mul_assoc] using
        sigma_even_abc_96_lc52 hABC hq2 hF1.2.1 (Nat.mul_pos P.hp_prime.pos hq1.pos) hF2.2.2.2.2.2.2
    have hEu : (P.p : ℝ) ^ (95 * P.α - 196) < K (1 / 96) ^ 192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 97 := by
      have h := euler_abc_96_s_bound_lc52 hABC P hα5
      rwa [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) by exact_mod_cast hs_q1q2] at h
    have hR23 := regime23_bounds_lc52 (by exact_mod_cast P.hp_prime.one_le)
      (by exact_mod_cast hq1.pos) (by exact_mod_cast hq2.pos) (by exact_mod_cast hlt) hK hEu
    have hq1_1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1.one_le
    have hq2_1 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq2.one_le
    rcases (by have := hF1.2.1; omega : 2 ≤ e₂ ∨ e₂ = 1) with he2_2 | he2_1
    · exact hR23.1 hα5 (lt_of_le_of_lt (pow_le_pow_right₀ hq1_1 (by have := hF1.1; omega)) hE1_gen)
        (lt_of_le_of_lt (pow_le_pow_right₀ hq2_1 (by omega)) hE2_gen)
    · have hE2 : (q₂ : ℝ) ^ 94 < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (q₁ : ℝ) ^ 97 := by
        simpa only [he2_1, show 192 * 1 - 98 = 94 by decide] using hE2_gen
      rcases (by have := P.hα4; omega : P.α = 5 ∨ 9 ≤ P.α) with hα5_eq | hα9
      · have hEq2 := hF2.2.2.2.2.1; conv_lhs at hEq2 => rw [he2_1, sigma_sq_eq_phi3_lc52 hq2]
        exact alpha5_e2_one_bound_lc52 hABC P hα5_eq hq1 hq2 hq2_odd hlt hs_q1q2
          ((Nat.coprime_primes P.hp_prime hq2).mpr hF1.2.2.2.1) hEq2
      · rcases (by have := hF1.1; omega : e₁ = 1 ∨ 2 ≤ e₁) with he1_1 | he1_2
        · have hEq1 := hF1.2.2.2.2.1; conv_lhs at hEq1 => rw [he1_1, sigma_sq_eq_phi3_lc52 hq1]
          have hEq2 := hF2.2.2.2.2.1; conv_lhs at hEq2 => rw [he2_1, sigma_sq_eq_phi3_lc52 hq2]
          exact alpha_ge9_e1_e2_one_bound_lc52 hABC P hα9 hq1 hq2 hq1_ge3 hlt hs_q1q2
            hEq1 (by have := hF1.2.2.2.2.2.1; omega) hEq2 (by have := hF2.2.2.2.2.2.1; omega) hE2
        · exact hR23.2 hα9 (lt_of_le_of_lt (pow_le_pow_right₀ hq1_1 (by omega)) hE1_gen) hE2

/-! ### Block 3 — Effective Global Closure `n < B(K)`, `ResLockCAlphaGe5` Upgrade & Anti-Spoof -/

/-- **[Block 3 — Global Effective Closure of `5 ≤ α ∧ p ^ α < m ∧ ω(d) ≤ 2`]**
(0 `Poly = 0`, anti-`IMP-12`): combines `lock_c_alpha_ge_five_omega_le_two_p_pow_bound` with
`nielsen_bridge_and_alpha_ge_five_small_euler_bounds` to bound every odd perfect number in this stratum. -/
theorem lock_c_alpha_ge_five_omega_le_two_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → omega P.index ≤ 2 → n < B := by
  set X : ℕ := Nat.ceil ((max (K (1 / 96)) 1) ^ 27)
  refine ⟨2 ^ (4 ^ (1 + 2 + Nat.log 9 X)), fun n hodd hperf P hα5 hp_lt hω2 ↦ ?_⟩
  have hbound := lock_c_alpha_ge_five_omega_le_two_p_pow_bound K hABC n hodd hperf P hα5 hp_lt hω2
  have hX_lt : P.p ^ P.α < X := by
    exact_mod_cast (by push_cast; exact lt_of_lt_of_le hbound (Nat.le_ceil _) : ((P.p ^ P.α : ℕ) : ℝ) < (X : ℝ))
  exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 2 X hω2 hX_lt).2

/-- **[Block 3 — Unconditional Upgrade of `ResLockCAlphaGe5` to `3 ≤ omega P.index`]**
(0 `Poly = 0`, anti-`IMP-12`): beyond `B(K)`, every survivor of `ResLockCAlphaGe5` satisfies `3 ≤ ω(d)`. -/
theorem resLockCAlphaGe5_omega_ge_three_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (a b R K_d S n : ℕ), B ≤ n → Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n), ResLockCAlphaGe5 a b R K_d S n P → 3 ≤ omega P.index := by
  obtain ⟨B, hB⟩ := lock_c_alpha_ge_five_omega_le_two_closed_of_effective_abc K hABC
  refine ⟨B, fun a b R K_d S n hn hodd hperf P hC ↦ ?_⟩
  by_contra hlt; have := hB n hodd hperf P hC.hα5 hC.hp_lt (by omega); omega

/-- **[Block 3 — Certified Anti-Spoof Filter on `descartesSpoof` (`100% ℕ`)]**:
Certifies on Descartes' spoof `198585576189 = 22021 * 3003 ^ 2` that `¬ Nat.Prime 22021`,
`¬ Nat.Perfect N`, formal `d = 819 = 3 ^ 2 * 7 * 13` satisfies `omega 819 = 3` (not `≤ 2`),
formal `22021 + 1 = 2 * 91 * 11 ^ 2`, and records the unique Reciprocal-`Φ₃` Vieta pair `(3, 13)`. -/
theorem descartesSpoof_lockC_alpha_ge5_omega2_filter :
    let N := (spoofValue descartesSpoof).natAbs
    IsSpoofPerfect descartesSpoof ∧
    N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
    819 = 3 ^ 2 * 7 * 13 ∧ omega 819 = 3 ∧ ¬ (omega 819 ≤ 2) ∧
    22021 + 1 = 2 * 91 * 11 ^ 2 ∧ 91 = 7 * 13 ∧
    3 ^ 2 + 13 ^ 2 + 3 + 13 + 1 = 5 * 3 * 13 := by
  have hf := descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter
  dsimp only at hf
  exact ⟨descartesSpoof_isSpoofPerfect, hf.1.1, hf.1.2.1, hf.1.2.2.1,
    hf.2.1.1, hf.2.1.2.1, by rw [hf.2.1.2.1]; decide, by decide, by decide, by decide⟩

end Strategy.Proofs
